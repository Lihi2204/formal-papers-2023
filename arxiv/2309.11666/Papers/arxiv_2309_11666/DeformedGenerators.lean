module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2309_11666.ScalarBregman
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deformed Logarithmic Generators and Concrete Bregman Regularizers on $[0, 1]$

This module develops the correspondence between regular scalar Bregman generators $U$ on $[0, 1]$
and deformed logarithmic derivatives $L = U'$ on $(0, 1]$, together with the Kullback–Leibler
model generator $U_o$, Fermi–Dirac generator $U_{\mathrm{s}}$ and its domain-scaled versions,
Tsallis $q$-logarithm $\ln_q$, upper-incomplete-gamma power-logarithm family $(L_\alpha,
\ell_\alpha, U_\alpha)$, and inverse complementary error function generator $(H, W_1^a)$,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_11666.IsDeformedLogGen`, `integralGen`, `normalizedDeformedLog`: deformed
  logarithmic derivative conditions on $(0, 1]$, primitive $U_L(r) = \int_0^r L(t)\,\mathrm{d}t$,
  integral formulas for $d_{U_L}$, equivalence with `IsRegularBregmanGen`, and normalization $\ell$.
* `klUnitGen`, `fermiDiracGen`, `scaledFermiDiracGen`: Kullback–Leibler generator $U_o$, closed
  forms for $U_o'$, $U_o''$, $e_{U_o}$, $R_{U_o}$, $\nu_{U_o}$, and $d_{U_o}$, boundary singularity
  of $U_{\mathrm{s}}$ at $r = 1$, and regularity of $(U_{\mathrm{s}})_1^a$ for $a > 1$.
* `qLogReal`: Tsallis $q$-logarithm $\ln_q$, integral formula, and `IsDeformedLogGen (qLogReal q)
  ↔ q = 1` via sharp bounds on $\lim_{t \downarrow 0} \ln_q(t)$ and monotonicity of $t \ln_q'(t)$.
* `powerLogGen`, `normPowerLogGen`, `incompleteGammaGen`: deformed power-logarithm $L_\alpha$ with
  `IsDeformedLogGen (powerLogGen α) ↔ α ∈ Ioc 0 1`, normalized family $\ell_\alpha$, upper
  incomplete gamma generator $U_\alpha$, and explicit $e_{U_\alpha}$.
* `erfcHalf`, `erfcInvGen`, `scaledErfcGen`: rescaled complementary error function, smooth inverse
  $H$, sharp identity $\inf_{t \in (0, 1)} \frac{t H(t)}{2} H'(t) = \lim_{t \downarrow 0}
  \frac{t H(t)}{2} H'(t) = -1$, monotonicity of $t H'(t)$, and regularity of $W_1^a$ for $a > 1$.

## Source correspondence

* Section 1 (`main.tex` lines 311–321) & Subsection 5.1 (Model case, lines 1430–1503):
  `klUnitGen` API, `fermiDiracGen`, `not_contDiffOn_one_fermiDiracGen_Ioc`, `scaledFermiDiracGen`.
* Subsection 4.1 (Assumption 4.1, lines 1022–1057) & Remark 4.2 (lines 1082–1088):
  `IsDeformedLogGen`, `integralGen`, `normalizedDeformedLog`, and primitive/derivative equivalence.
* Subsection 5.2 (lines 1506–1544): `qLogReal` and `isDeformedLogGen_qLogReal_iff`.
* Subsection 5.3 (Upper incomplete gamma function, lines 1546–1627): `powerLogGen`,
  `normPowerLogGen`,
  `incompleteGammaGen`, `derivInv_incompleteGammaGen`.
* Subsection 5.4 (Complementary error function, lines 1628–1705): `isDeformedLogGen_comp_inv_mul`,
  `erfcHalf`, `erfcInvGen`, `sInf_and_tendsto_erfcInvGen_ratio`, `scaledErfcGen`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2309_11666

/-! ### 1. Deformed Logarithmic Derivative Generators and Primitive Bregman Generators -/

/-- A deformed logarithmic derivative generator on $(0, 1]$: continuous on $(0, 1]$, continuously
differentiable on $(0, 1)$ with $L' > 0$ on $(0, 1)$, diverging to $-\infty$ as $t \downarrow 0$,
and such that $t \mapsto t L'(t)$ is non-decreasing on $(0, 1)$. -/
@[expose] def IsDeformedLogGen (L : ℝ → ℝ) : Prop :=
  ContinuousOn L (Ioc 0 1) ∧ ContDiffOn ℝ 1 L (Ioo 0 1) ∧
    (∀ t ∈ Ioo 0 1, 0 < deriv L t) ∧ Tendsto L (𝓝[>] 0) atBot ∧
    MonotoneOn (fun t ↦ t * deriv L t) (Ioo 0 1)

/-- Definitional equality for `IsDeformedLogGen`. -/
theorem isDeformedLogGen_def (L : ℝ → ℝ) :
    IsDeformedLogGen L = (ContinuousOn L (Ioc 0 1) ∧ ContDiffOn ℝ 1 L (Ioo 0 1) ∧
      (∀ t ∈ Ioo 0 1, 0 < deriv L t) ∧ Tendsto L (𝓝[>] 0) atBot ∧
      MonotoneOn (fun t ↦ t * deriv L t) (Ioo 0 1)) := rfl

/-- Logical characterization of `IsDeformedLogGen`. -/
@[grind =] theorem isDeformedLogGen_iff {L : ℝ → ℝ} :
    IsDeformedLogGen L ↔ ContinuousOn L (Ioc 0 1) ∧ ContDiffOn ℝ 1 L (Ioo 0 1) ∧
      (∀ t ∈ Ioo 0 1, 0 < deriv L t) ∧ Tendsto L (𝓝[>] 0) atBot ∧
      MonotoneOn (fun t ↦ t * deriv L t) (Ioo 0 1) := Iff.rfl

private lemma IsDeformedLogGen.hasDerivAt_of_mem_Ioo {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {t : ℝ}
    (ht : t ∈ Ioo 0 1) : HasDerivAt L (deriv L t) t :=
  ((hL.2.1.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
private lemma IsDeformedLogGen.continuousOn_deriv {L : ℝ → ℝ} (hL : IsDeformedLogGen L) :
    ContinuousOn (deriv L) (Ioo 0 1) :=
  (hL.2.1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr fun _ ht ↦
    (derivWithin_of_isOpen isOpen_Ioo ht).symm
private lemma IsDeformedLogGen.strictMonoOn {L : ℝ → ℝ} (hL : IsDeformedLogGen L) :
    StrictMonoOn L (Ioc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioc 0 1) hL.1 fun t ht ↦ by
    rw [interior_Ioc] at ht; exact hL.2.2.1 t ht

private lemma IsDeformedLogGen.congr {L₁ L₂ : ℝ → ℝ} (hL₁ : IsDeformedLogGen L₁)
    (heq : EqOn L₁ L₂ (Ioc 0 1)) : IsDeformedLogGen L₂ := by
  have heq_Ioo : EqOn L₁ L₂ (Ioo 0 1) := heq.mono Ioo_subset_Ioc_self
  have hd_eq : ∀ t ∈ Ioo 0 1, deriv L₂ t = deriv L₁ t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hx ↦
      (heq_Ioo hx).symm)
  refine ⟨hL₁.1.congr heq.symm, hL₁.2.1.congr heq_Ioo.symm,
    fun t ht ↦ by rw [hd_eq t ht]; exact hL₁.2.2.1 t ht,
    hL₁.2.2.2.1.congr' (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦ heq ht),
    fun a ha b hb hab ↦ ?_⟩
  dsimp only; rw [hd_eq a ha, hd_eq b hb]; exact hL₁.2.2.2.2 ha hb hab

private lemma IsRegularBregmanGen.congr {U₁ U₂ : ℝ → ℝ} (hU₁ : IsRegularBregmanGen U₁)
    (heq : EqOn U₁ U₂ (Icc 0 1)) : IsRegularBregmanGen U₂ := by
  have heq_Ioc : EqOn U₁ U₂ (Ioc 0 1) := heq.mono Ioc_subset_Icc_self
  have heq_Ioo : EqOn U₁ U₂ (Ioo 0 1) := heq.mono Ioo_subset_Icc_self
  have hd2_eq : ∀ r ∈ Ioo 0 1, iteratedDeriv 2 U₂ r = iteratedDeriv 2 U₁ r := fun r hr ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one, Filter.EventuallyEq.deriv_eq
        (Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs ↦ Filter.EventuallyEq.deriv_eq
          (Eventually.mono (isOpen_Ioo.mem_nhds hs) fun _ hx ↦ (heq_Ioo hx).symm))]
  have hud_eq : ∀ r ∈ Ioc 0 1, unitDeriv U₂ r = unitDeriv U₁ r := fun r hr ↦
    derivWithin_congr heq_Ioc.symm (heq_Ioc hr).symm
  refine ⟨hU₁.1.congr heq.symm, hU₁.2.1.congr heq_Ioc.symm, hU₁.2.2.1.congr heq_Ioo.symm,
    fun r hr ↦ by rw [hd2_eq r hr]; exact hU₁.2.2.2.1 r hr,
    hU₁.2.2.2.2.1.congr' (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun r hr ↦
      (hud_eq r hr).symm), fun a ha b hb hab ↦ ?_⟩
  dsimp only; rw [hd2_eq a ha, hd2_eq b hb]; exact hU₁.2.2.2.2.2 ha hb hab

/-- Every deformed logarithmic generator $L$ is integrable on $(0, r]$ for $r \in [0, 1]$. -/
theorem integrableOn_of_isDeformedLogGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {r : ℝ}
    (hr : r ∈ Icc 0 1) : IntegrableOn L (Ioc 0 r) := by
  suffices h01 : IntegrableOn L (Ioc 0 1) from h01.mono_set (Ioc_subset_Ioc_right hr.2)
  have hright : IntegrableOn L (Ioc (1 / 2) 1) :=
    ((hL.1.mono fun t (ht : t ∈ Icc (1 / 2) 1) ↦
      ⟨by linarith [ht.1], ht.2⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  let t₀ : ℝ := 1 / 2; have ht₀_Ioo : t₀ ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let c : ℝ := t₀ * deriv L t₀; have hc_pos : 0 < c := mul_pos ht₀_Ioo.1 (hL.2.2.1 t₀ ht₀_Ioo)
  have hbound : ∀ t ∈ Ioc 0 t₀,
      L t₀ - c * Real.log t₀ - c * (-Real.log t) ≤ L t ∧ L t ≤ L t₀ := fun t ht ↦ by
    refine ⟨?_, hL.strictMonoOn.monotoneOn ⟨ht.1, ht.2.trans (by norm_num)⟩
      ⟨ht₀_Ioo.1, ht₀_Ioo.2.le⟩ ht.2⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · linarith
    · let g : ℝ → ℝ := fun s ↦ L s - c * Real.log s
      have hsub : Icc t t₀ ⊆ Ioo 0 1 := fun s hs ↦
        ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀_Ioo.2⟩
      have hg_cont : ContinuousOn g (Icc t t₀) :=
        (hL.1.mono (fun s hs ↦ Ioo_subset_Ioc_self (hsub hs))).sub
          (continuousOn_const.mul (ContinuousOn.log continuousOn_id fun s hs ↦ (hsub hs).1.ne'))
      have hg_deriv : ∀ s ∈ interior (Icc t t₀),
          HasDerivAt g (deriv L s - c * s⁻¹) s := fun s hs ↦ by
        rw [interior_Icc] at hs; have hs' := hsub ⟨hs.1.le, hs.2.le⟩
        exact (hL.hasDerivAt_of_mem_Ioo hs').fun_sub ((Real.hasDerivAt_log hs'.1.ne').const_mul c)
      have hg_anti : AntitoneOn g (Icc t t₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t t₀) hg_cont
          (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [(hg_deriv s hs).deriv]; rw [interior_Icc] at hs
            have hs' := hsub ⟨hs.1.le, hs.2.le⟩
            have hle : deriv L s ≤ c * s⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀' hs'.1]; exact hL.2.2.2.2 hs' ht₀_Ioo hs.2.le
            linarith
      have hgt := hg_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      dsimp only [g] at hgt; linarith
  have hlog_int : IntegrableOn (fun t : ℝ ↦ -Real.log t) (Ioc 0 t₀) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ t₀)).mp
      intervalIntegral.intervalIntegrable_log').neg
  let M : ℝ := |L t₀ - c * Real.log t₀| + |L t₀|
  have hdom : IntegrableOn (fun t : ℝ ↦ M + c * (-Real.log t)) (Ioc 0 t₀) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hlog_int.const_mul c)
  have hleft : IntegrableOn L (Ioc 0 t₀) := by
    refine hdom.mono' ((hL.1.mono (Ioc_subset_Ioc_right (by norm_num))).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hb := hbound t ht
    have hlog_nn : 0 ≤ -Real.log t :=
      neg_nonneg.mpr (Real.log_nonpos ht.1.le (ht.2.trans (by norm_num)))
    rw [Real.norm_eq_abs, abs_le]
    have h1 := le_abs_self (L t₀ - c * Real.log t₀); have h2 := neg_abs_le (L t₀ - c * Real.log t₀)
    have h3 := le_abs_self (L t₀); have h4 := neg_abs_le (L t₀)
    constructor <;> dsimp only [M] <;> nlinarith [hc_pos.le]
  refine (hleft.union hright).mono_set fun x hx ↦ ?_
  rwa [Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]

/-- Primitive generator $U_L(r) := \int_{(0, r]} L(t)\,\mathrm{d}t$ of $L$. -/
@[expose] noncomputable def integralGen (L : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in Ioc 0 r, L t

/-- Unfolding equation for `integralGen`. -/
theorem integralGen_def (L : ℝ → ℝ) (r : ℝ) : integralGen L r = ∫ t in Ioc 0 r, L t := rfl

/-- At $r = 0$, the primitive generator vanishes. -/
@[simp] theorem integralGen_zero (L : ℝ → ℝ) : integralGen L 0 = 0 := by simp [integralGen]

private lemma integralGen_eq_intervalIntegral {L : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    integralGen L r = ∫ t in (0 : ℝ)..r, L t := (intervalIntegral.integral_of_le hr).symm

private lemma integralGen_congr {L₁ L₂ : ℝ → ℝ} (heq : EqOn L₁ L₂ (Ioc 0 1)) {r : ℝ}
    (hr : r ∈ Icc 0 1) : integralGen L₁ r = integralGen L₂ r :=
  setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ heq ⟨ht.1, ht.2.trans hr.2⟩

private lemma hasDerivWithinAt_integralGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {r : ℝ}
    (hr : r ∈ Ioc 0 1) : HasDerivWithinAt (integralGen L) (L r) (Ioc 0 1) r := by
  have hint01 : IntervalIntegrable L volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_of_isDeformedLogGen hL ⟨zero_le_one, le_rfl⟩)
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hset : (Ioc 0 1 : Set ℝ) =ᶠ[𝓝 1] Iic 1 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    have hc1 : ContinuousWithinAt L (Iic 1) 1 :=
      (continuousWithinAt_congr_set hset.symm).mpr (hL.1 1 hr)
    have hmeas : StronglyMeasurableAtFilter L (𝓝[≤] 1) volume := by
      rw [← nhdsWithin_Ioc_eq_nhdsLE zero_lt_one]
      exact hL.1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc 1
    have hprim' : HasDerivWithinAt (integralGen L) (L 1) (Iic 1) 1 :=
      (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic 1) (t := Iic 1)
        hint01 hmeas hc1).congr_of_eventuallyEq
          (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
            fun s (hs : 0 < s) ↦ integralGen_eq_intervalIntegral hs.le)
          (integralGen_eq_intervalIntegral zero_le_one)
    exact (hasDerivWithinAt_congr_set hset).mpr hprim'
  · have hint_r : IntervalIntegrable L volume 0 r := hint01.mono_set (by
      rw [uIcc_of_le hr.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hr.2)
    have hc_at : ContinuousAt L r := (hL.1 r hr).continuousAt (Ioc_mem_nhds hr.1 hlt)
    have hmeas : StronglyMeasurableAtFilter L (𝓝 r) volume :=
      (hL.1.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr.1, hlt⟩
    exact ((intervalIntegral.integral_hasDerivAt_right hint_r hmeas hc_at).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hr.1)
        fun s (hs : 0 < s) ↦ integralGen_eq_intervalIntegral hs.le)).hasDerivWithinAt

/-- For a deformed logarithmic generator $L$ and $r \in (0, 1]$, `unitDeriv (integralGen L) r =
L r`. -/
theorem unitDeriv_integralGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    unitDeriv (integralGen L) r = L r :=
  (hasDerivWithinAt_integralGen hL hr).derivWithin (uniqueDiffOn_Ioc 0 1 r hr)

private lemma hasDerivAt_integralGen_of_mem_Ioo {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt (integralGen L) (L r) r :=
  (hasDerivWithinAt_integralGen hL ⟨hr.1, hr.2.le⟩).hasDerivAt
    (mem_nhds_iff.mpr ⟨Ioo 0 1, Ioo_subset_Ioc_self, isOpen_Ioo, hr⟩)

/-- For a deformed logarithmic generator $L$ and $r \in (0, 1)$, `(integralGen L)'' r = L'(r)`. -/
theorem iteratedDeriv_two_integralGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : iteratedDeriv 2 (integralGen L) r = deriv L r := by
  have hd_eq : deriv (integralGen L) =ᶠ[𝓝 r] L :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      (hasDerivAt_integralGen_of_mem_Ioo hL hs).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hd_eq]

/-- If $L$ is a deformed logarithmic generator, then its primitive $U_L$ is a regular scalar
Bregman generator on $[0, 1]$. -/
theorem isRegularBregmanGen_integralGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) :
    IsRegularBregmanGen (integralGen L) := by
  have hint01 : IntervalIntegrable L volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_of_isDeformedLogGen hL ⟨zero_le_one, le_rfl⟩)
  have hprim_cont : ContinuousOn (fun b ↦ ∫ t in (0 : ℝ)..b, L t) (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint01 left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hc
  have hc1 : ContDiffOn ℝ 1 (integralGen L) (Ioc 0 1) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mpr
      ⟨fun r hr ↦ (hasDerivWithinAt_integralGen hL hr).differentiableWithinAt,
        hL.1.congr fun r hr ↦ unitDeriv_integralGen hL hr⟩
  have hc2 : ContDiffOn ℝ 2 (integralGen L) (Ioo 0 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦
        (hasDerivAt_integralGen_of_mem_Ioo hL hr).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hL.2.1.congr fun r hr ↦ (hasDerivAt_integralGen_of_mem_Ioo hL hr).deriv⟩
  refine ⟨hprim_cont.congr (fun _ hr ↦ integralGen_eq_intervalIntegral hr.1), hc1, hc2,
    fun r hr ↦ ?_, ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [iteratedDeriv_two_integralGen hL hr]; exact hL.2.2.1 r hr
  · exact hL.2.2.2.1.congr' (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun r hr ↦
      (unitDeriv_integralGen hL hr).symm)
  · dsimp only; rw [iteratedDeriv_two_integralGen hL ha, iteratedDeriv_two_integralGen hL hb]
    exact hL.2.2.2.2 ha hb hab

/-- Single-integral formula $d_{U_L}(r, r_0) = \int_{r_0}^r (L(t) - L(r_0))\,\mathrm{d}t$ for
$r \in [0, 1]$ and $r_0 \in (0, 1]$. -/
theorem scalarBregmanReal_integralGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) {r r₀ : ℝ}
    (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) :
    scalarBregmanReal (integralGen L) r r₀ = ∫ t in r₀..r, (L t - L r₀) := by
  have hint01 : IntervalIntegrable L volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_of_isDeformedLogGen hL ⟨zero_le_one, le_rfl⟩)
  have hint_sub : ∀ {x : ℝ}, x ∈ Icc 0 1 → IntervalIntegrable L volume 0 x := fun hx ↦
    hint01.mono_set
      (by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have hint_rr₀ : IntervalIntegrable L volume r₀ r :=
    hint01.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨hr₀.1.le, hr₀.2⟩ hr)
  rw [scalarBregmanReal_def, integralGen_eq_intervalIntegral hr.1,
    integralGen_eq_intervalIntegral hr₀.1.le, unitDeriv_integralGen hL hr₀,
    intervalIntegral.integral_interval_sub_left (hint_sub hr) (hint_sub ⟨hr₀.1.le, hr₀.2⟩),
    intervalIntegral.integral_sub hint_rr₀ intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegral_deriv_eq_sub_of_isDeformedLogGen {L : ℝ → ℝ}
    (hL : IsDeformedLogGen L) {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    ∫ s in x..y, deriv L s = L y - L x := by
  have hint_ioc : ∀ a ∈ Ioc (0 : ℝ) 1, IntegrableOn (deriv L) (Ioc a 1) := by
    intro a ha; rcases eq_or_lt_of_le ha.2 with rfl | ha1; · simp
    let b : ℕ → ℝ := fun n ↦ 1 - (1 - a) / ((n : ℝ) + 2)
    have hb_mem : ∀ n : ℕ, b n ∈ Ioo a 1 := fun n ↦
      ⟨by dsimp [b]; linarith [div_lt_self (sub_pos.mpr ha1) (by linarith : (1 : ℝ) < n + 2)],
       by dsimp [b]; linarith [div_pos (sub_pos.mpr ha1) (by linarith : (0 : ℝ) < n + 2)]⟩
    have hb_lim : Tendsto b atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa [b] using tendsto_const_nhds.sub h0
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
      (I := L 1 - L a) (fun n ↦ ?_) hb_lim (Eventually.of_forall fun n ↦ ?_)
    · have hsub : Icc a (b n) ⊆ Ioo 0 1 := fun s hs ↦
        ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 (hb_mem n).2⟩
      exact (hL.continuousOn_deriv.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hsub : Icc a (b n) ⊆ Ioo 0 1 := fun s hs ↦
        ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 (hb_mem n).2⟩
      have hcongr : EqOn (fun s ↦ ‖deriv L s‖) (deriv L) (Ioc a (b n)) := fun s hs ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hL.2.2.1 s (hsub (Ioc_subset_Icc_self hs))).le]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le (hb_mem n).1.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hL.hasDerivAt_of_mem_Ioo (hsub (by rwa [uIcc_of_le (hb_mem n).1.le] at hs)))
          (hL.continuousOn_deriv.mono (by rwa [uIcc_of_le (hb_mem n).1.le])).intervalIntegrable]
      exact sub_le_sub_right (hL.strictMonoOn.monotoneOn
        ⟨(hb_mem n).1.trans' ha.1, (hb_mem n).2.le⟩ ⟨zero_lt_one, le_rfl⟩ (hb_mem n).2.le) _
  have hint : ∀ {u v : ℝ}, u ∈ Ioc 0 1 → v ∈ Ioc 0 1 → u ≤ v →
      ∫ s in u..v, deriv L s = L v - L u := fun hu hv huv ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hL.1.mono fun s hs ↦ ⟨lt_of_lt_of_le hu.1 hs.1, hs.2.trans hv.2⟩)
      (fun s hs ↦ hL.hasDerivAt_of_mem_Ioo ⟨lt_of_lt_of_le hu.1 hs.1.le, lt_of_lt_of_le hs.2 hv.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        ((hint_ioc _ hu).mono_set (Ioc_subset_Ioc_right hv.2)))
  rcases le_or_gt x y with hxy | hyx
  · exact hint hx hy hxy
  · rw [intervalIntegral.integral_symm, hint hy hx hyx.le, neg_sub]

/-- Double-integral formula $d_{U_L}(r, r_0) = \int_{r_0}^r \int_{r_0}^t L'(s)\,\mathrm{d}s\,
\mathrm{d}t$ for $r \in [0, 1]$ and $r_0 \in (0, 1]$. -/
theorem scalarBregmanReal_integralGen_eq_double_integral {L : ℝ → ℝ} (hL : IsDeformedLogGen L)
    {r r₀ : ℝ} (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) :
    scalarBregmanReal (integralGen L) r r₀ = ∫ t in r₀..r, ∫ s in r₀..t, deriv L s := by
  rw [scalarBregmanReal_integralGen hL hr hr₀]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  have ht_Ioc : t ∈ Ioc 0 1 := by
    rcases le_or_gt r₀ r with hle | hlt
    · rw [uIoc_of_le hle] at ht; exact ⟨lt_of_lt_of_le hr₀.1 ht.1.le, ht.2.trans hr.2⟩
    · rw [uIoc_comm, uIoc_of_le hlt.le] at ht
      exact ⟨lt_of_le_of_lt hr.1 ht.1, ht.2.trans hr₀.2⟩
  exact (intervalIntegral_deriv_eq_sub_of_isDeformedLogGen hL hr₀ ht_Ioc).symm

/-- Converse correspondence: if $U$ is a regular scalar Bregman generator on $[0, 1]$, then
`unitDeriv U` is a deformed logarithmic derivative generator on $(0, 1]$. -/
theorem IsRegularBregmanGen.isDeformedLogGen_unitDeriv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    IsDeformedLogGen (unitDeriv U) := by
  have hc2 := hU.2.2.1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hc2
  have hd_eq : ∀ t ∈ Ioo 0 1, deriv (unitDeriv U) t = iteratedDeriv 2 U t := fun t ht ↦ by
    have hev : unitDeriv U =ᶠ[𝓝 t] deriv U :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ unitDeriv_eq_deriv_of_mem_Ioo hs
    rw [Filter.EventuallyEq.deriv_eq hev, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  refine ⟨hU.isBregmanGen.continuousOn_unitDeriv,
    hc2.2.2.congr (fun t ht ↦ unitDeriv_eq_deriv_of_mem_Ioo ht),
    fun t ht ↦ by rw [hd_eq t ht]; exact hU.2.2.2.1 t ht, hU.2.2.2.2.1, fun a ha b hb hab ↦ ?_⟩
  dsimp only; rw [hd_eq a ha, hd_eq b hb]; exact hU.2.2.2.2.2 ha hb hab

private lemma eqOn_Icc_of_continuousOn_of_hasDerivAt_eq {U V f : ℝ → ℝ}
    (hU : ContinuousOn U (Icc 0 1)) (hV : ContinuousOn V (Icc 0 1)) (h0 : U 0 = V 0)
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt U (f r) r ∧ HasDerivAt V (f r) r) :
    ∀ r ∈ Icc 0 1, U r = V r := by
  have hdiff : ContinuousOn (fun r ↦ U r - V r) (Icc 0 1) := hU.sub hV
  have hd0 : ∀ r ∈ interior (Icc 0 1), HasDerivAt (fun s ↦ U s - V s) 0 r := fun r hr ↦ by
    rw [interior_Icc] at hr; simpa using (hd r hr).1.fun_sub (hd r hr).2
  have hdw : DifferentiableOn ℝ (fun s ↦ U s - V s) (interior (Icc 0 1)) :=
    fun r hr ↦ (hd0 r hr).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff hdw fun r hr ↦ (hd0 r hr).deriv.ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hdiff hdw fun r hr ↦ (hd0 r hr).deriv.le
  intro r hr
  have h1 := hmono ⟨le_rfl, zero_le_one⟩ hr hr.1; have h2 := hanti ⟨le_rfl, zero_le_one⟩ hr hr.1
  dsimp only at h1 h2; linarith

/-- Recovering a regular Bregman generator from its derivative: for $r \in [0, 1]$,
$\int_{(0, r]} U'(t)\,\mathrm{d}t = U(r) - U(0)$. -/
theorem integralGen_unitDeriv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {r : ℝ}
    (hr : r ∈ Icc 0 1) : integralGen (unitDeriv U) r = U r - U 0 := by
  have hL := hU.isDeformedLogGen_unitDeriv
  exact eqOn_Icc_of_continuousOn_of_hasDerivAt_eq
    (isRegularBregmanGen_integralGen hL).1 (hU.1.sub continuousOn_const) (by simp)
    (fun s hs ↦ ⟨hasDerivAt_integralGen_of_mem_Ioo hL hs, by
      rw [unitDeriv_eq_deriv_of_mem_Ioo hs]
      exact (hU.isBregmanGen.differentiableAt_of_mem_Ioo hs).hasDerivAt.sub_const (U 0)⟩) r hr

/-- Normalized deformed logarithmic derivative
$\ell(t) := (L(1) - \int_0^1 L(s)\,\mathrm{d}s)^{-1} (L(t) - \int_0^1 L(s)\,\mathrm{d}s)$. -/
@[expose] noncomputable def normalizedDeformedLog (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L 1 - ∫ s in Ioc 0 1, L s)⁻¹ * (L t - ∫ s in Ioc 0 1, L s)

/-- Unfolding equation for `normalizedDeformedLog`. -/
theorem normalizedDeformedLog_def (L : ℝ → ℝ) (t : ℝ) :
    normalizedDeformedLog L t =
      (L 1 - ∫ s in Ioc 0 1, L s)⁻¹ * (L t - ∫ s in Ioc 0 1, L s) := rfl

/-- For any deformed logarithmic generator $L$, $L(1) - \int_{(0, 1]} L(s)\,\mathrm{d}s > 0$. -/
theorem sub_integral_pos_of_isDeformedLogGen {L : ℝ → ℝ} (hL : IsDeformedLogGen L) :
    0 < L 1 - ∫ s in Ioc 0 1, L s := by
  have hlt := (isRegularBregmanGen_integralGen hL).isBregmanGen.sub_lt_mul_unitDeriv
    (r := 0) (r₀ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_lt_one, le_rfl⟩ zero_ne_one
  rw [unitDeriv_integralGen hL ⟨zero_lt_one, le_rfl⟩, integralGen_zero, integralGen_def] at hlt
  linarith

/-- Normalization preserves `IsDeformedLogGen`. -/
theorem isDeformedLogGen_normalizedDeformedLog {L : ℝ → ℝ} (hL : IsDeformedLogGen L) :
    IsDeformedLogGen (normalizedDeformedLog L) := by
  let m : ℝ := ∫ s in Ioc 0 1, L s; let c : ℝ := (L 1 - m)⁻¹
  have hc : 0 < c := inv_pos.mpr (sub_integral_pos_of_isDeformedLogGen hL)
  have hd : ∀ t ∈ Ioo 0 1, deriv (normalizedDeformedLog L) t = c * deriv L t := fun t ht ↦
    (((hL.hasDerivAt_of_mem_Ioo ht).sub_const m).const_mul c).deriv
  refine ⟨continuousOn_const.mul (hL.1.sub continuousOn_const),
    contDiffOn_const.mul (hL.2.1.sub contDiffOn_const),
    fun t ht ↦ by rw [hd t ht]; exact mul_pos hc (hL.2.2.1 t ht),
    ((hL.2.2.2.1.atBot_add (tendsto_const_nhds (x := -m))).const_mul_atBot hc).congr
      fun _ ↦ by simp [normalizedDeformedLog, c, m, sub_eq_add_neg], fun a ha b hb hab ↦ ?_⟩
  dsimp only; rw [hd a ha, hd b hb]
  linarith [mul_le_mul_of_nonneg_left (hL.2.2.2.2 ha hb hab) hc.le]

/-- The primitive of `normalizedDeformedLog L` satisfies $U_\ell(0) = U_\ell(1) = 0$ and
$U_\ell'(1) = 1$. -/
theorem integralGen_normalizedDeformedLog_normalized {L : ℝ → ℝ} (hL : IsDeformedLogGen L) :
    integralGen (normalizedDeformedLog L) 0 = 0 ∧
      integralGen (normalizedDeformedLog L) 1 = 0 ∧
      unitDeriv (integralGen (normalizedDeformedLog L)) 1 = 1 := by
  have hpos := sub_integral_pos_of_isDeformedLogGen hL
  have hintL := integrableOn_of_isDeformedLogGen hL ⟨zero_le_one, le_rfl⟩
  refine ⟨integralGen_zero _, ?_, ?_⟩
  · rw [integralGen_def]; simp only [normalizedDeformedLog_def]
    rw [integral_const_mul, integral_sub hintL (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; ring
  · rw [unitDeriv_integralGen (isDeformedLogGen_normalizedDeformedLog hL) ⟨zero_lt_one, le_rfl⟩,
      normalizedDeformedLog_def, inv_mul_cancel₀ hpos.ne']

/-- Domain-scaling regularity for interior deformed logarithmic functions: if $L$ is $C^1$ on
$(0, 1)$ with $L' > 0$, $\lim_{t \downarrow 0} L(t) = -\infty$, and $t \mapsto t L'(t)$
monotone on $(0, 1)$, then $t \mapsto L(a^{-1} t)$ satisfies `IsDeformedLogGen` for $a > 1$. -/
theorem isDeformedLogGen_comp_inv_mul {L : ℝ → ℝ} (hL_diff : ContDiffOn ℝ 1 L (Ioo 0 1))
    (hL_pos : ∀ t ∈ Ioo 0 1, 0 < deriv L t) (hL_bot : Tendsto L (𝓝[>] 0) atBot)
    (hL_mono : MonotoneOn (fun t ↦ t * deriv L t) (Ioo 0 1)) {a : ℝ} (ha : 1 < a) :
    IsDeformedLogGen (fun t ↦ L (a⁻¹ * t)) := by
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans ha)
  have hainv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hmaps_Ioc : MapsTo (fun t ↦ a⁻¹ * t) (Ioc 0 1) (Ioo 0 1) := fun t ht ↦
    ⟨mul_pos hainv_pos ht.1, (mul_le_of_le_one_right hainv_pos.le ht.2).trans_lt hainv_lt⟩
  have hd : ∀ t ∈ Ioo 0 1, deriv (fun s ↦ L (a⁻¹ * s)) t = a⁻¹ * deriv L (a⁻¹ * t) := fun t ht ↦ by
    have hmem := hmaps_Ioc ⟨ht.1, ht.2.le⟩
    have hdL : HasDerivAt L (deriv L (a⁻¹ * t)) (a⁻¹ * t) :=
      ((hL_diff.differentiableOn one_ne_zero _ hmem).differentiableAt
        (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    simpa [Function.comp_def, mul_comm] using (hdL.comp t ((hasDerivAt_id t).const_mul a⁻¹)).deriv
  have hmul : Tendsto (fun t : ℝ ↦ a⁻¹ * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul a⁻¹,
      Eventually.mono self_mem_nhdsWithin fun _ ht ↦ mul_pos hainv_pos ht⟩
  refine ⟨hL_diff.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmaps_Ioc,
    hL_diff.comp (contDiffOn_const.mul contDiffOn_id) (hmaps_Ioc.mono_left Ioo_subset_Ioc_self),
    fun t ht ↦ by rw [hd t ht]; exact mul_pos hainv_pos (hL_pos _ (hmaps_Ioc ⟨ht.1, ht.2.le⟩)),
    hL_bot.comp hmul, fun x hx y hy hxy ↦ ?_⟩
  dsimp only; rw [hd x hx, hd y hy]
  have hmul_eq (z f : ℝ) : z * (a⁻¹ * f) = (a⁻¹ * z) * f := by ring
  rw [hmul_eq, hmul_eq]
  exact hL_mono (hmaps_Ioc ⟨hx.1, hx.2.le⟩) (hmaps_Ioc ⟨hy.1, hy.2.le⟩)
    (mul_le_mul_of_nonneg_left hxy hainv_pos.le)

/-- Under the interior deformed-logarithmic hypotheses on $L$, `integralGen (fun t ↦ L (a⁻¹ * t))`
is a regular scalar Bregman generator for every $a > 1$. -/
theorem isRegularBregmanGen_integralGen_comp_inv_mul {L : ℝ → ℝ}
    (hL_diff : ContDiffOn ℝ 1 L (Ioo 0 1)) (hL_pos : ∀ t ∈ Ioo 0 1, 0 < deriv L t)
    (hL_bot : Tendsto L (𝓝[>] 0) atBot) (hL_mono : MonotoneOn (fun t ↦ t * deriv L t) (Ioo 0 1))
    {a : ℝ} (ha : 1 < a) : IsRegularBregmanGen (integralGen (fun t ↦ L (a⁻¹ * t))) :=
  isRegularBregmanGen_integralGen (isDeformedLogGen_comp_inv_mul hL_diff hL_pos hL_bot hL_mono ha)

/-- Change-of-variables identity $a \int_{(0, a^{-1} r]} L(t)\,\mathrm{d}t =
\int_{(0, r]} L(a^{-1} t)\,\mathrm{d}t$ for $a > 1$ and $r \in [0, 1]$. -/
theorem mul_integral_Ioc_inv_mul_eq_integralGen (L : ℝ → ℝ) {a : ℝ} (ha : 1 < a) {r : ℝ}
    (hr : r ∈ Icc 0 1) :
    a * ∫ t in Ioc 0 (a⁻¹ * r), L t = integralGen (fun t ↦ L (a⁻¹ * t)) r := by
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans ha)
  rw [integralGen_eq_intervalIntegral hr.1,
    intervalIntegral.integral_comp_mul_left (fun u ↦ L u) hainv_pos.ne',
    inv_inv, mul_zero, smul_eq_mul, intervalIntegral.integral_of_le (mul_nonneg hainv_pos.le hr.1)]

/-! ### 2. Model Kullback–Leibler Generator $U_o$ and Fermi–Dirac Generator $U_{\mathrm{s}}$ -/

/-- Model Kullback–Leibler scalar generator $U_o(r) = r \log r$ for $r > 0$, extended by $0$ for
$r \le 0$. -/
@[expose] noncomputable def klUnitGen (r : ℝ) : ℝ := if 0 < r then r * Real.log r else 0

/-- Unfolding equation for `klUnitGen`. -/
theorem klUnitGen_def (r : ℝ) : klUnitGen r = if 0 < r then r * Real.log r else 0 := rfl

/-- At $r = 0$, `klUnitGen 0 = 0`. -/
@[simp]
theorem klUnitGen_zero : klUnitGen 0 = 0 := by simp [klUnitGen]

/-- At $r = 1$, `klUnitGen 1 = 0`. -/
@[simp] theorem klUnitGen_one : klUnitGen 1 = 0 := by simp [klUnitGen]

/-- For $r > 0$, `klUnitGen r = r * Real.log r`. -/
theorem klUnitGen_of_pos {r : ℝ} (hr : 0 < r) : klUnitGen r = r * Real.log r := by
  simp [klUnitGen, hr]

/-- For $r \ge 0$, `klUnitGen r = r * Real.log r`. -/
theorem klUnitGen_eq_mul_log_of_nonneg {r : ℝ} (hr : 0 ≤ r) : klUnitGen r = r * Real.log r := by
  rcases eq_or_lt_of_le hr with rfl | hpos; · simp [klUnitGen]
  · exact klUnitGen_of_pos hpos

private lemma hasDerivAt_klUnitGen_of_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt klUnitGen (Real.log r + 1) r :=
  (Real.hasDerivAt_mul_log hr.ne').congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hr) fun _ hx ↦ klUnitGen_of_pos hx)

private lemma contDiffOn_klUnitGen_Ioi {n : WithTop ℕ∞} : ContDiffOn ℝ n klUnitGen (Ioi 0) :=
  (contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ (hx : _ ∈ Ioi 0) ↦ hx.ne')).congr
    fun _ hx ↦ klUnitGen_of_pos hx

/-- On $(0, 1]$, the boundary-safe derivative of `klUnitGen` is $\log r + 1$. -/
theorem unitDeriv_klUnitGen {r : ℝ} (hr : r ∈ Ioc 0 1) : unitDeriv klUnitGen r = Real.log r + 1 :=
  (hasDerivAt_klUnitGen_of_pos hr.1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 r hr)

/-- At $r = 1$, `unitDeriv klUnitGen 1 = 1`. -/
@[simp] theorem unitDeriv_klUnitGen_one : unitDeriv klUnitGen 1 = 1 := by
  rw [unitDeriv_klUnitGen ⟨zero_lt_one, le_rfl⟩, Real.log_one, zero_add]

/-- On $(0, 1)$, the second derivative of `klUnitGen` is $r^{-1}$. -/
theorem iteratedDeriv_two_klUnitGen {r : ℝ} (hr : r ∈ Ioo 0 1) :
    iteratedDeriv 2 klUnitGen r = r⁻¹ := by
  have hd_eq : deriv klUnitGen =ᶠ[𝓝 r] fun x ↦ Real.log x + 1 :=
    Eventually.mono (Ioi_mem_nhds hr.1) fun _ hx ↦ (hasDerivAt_klUnitGen_of_pos hx).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hd_eq]
  exact ((Real.hasDerivAt_log hr.1.ne').add_const 1).deriv

/-- The model generator `klUnitGen` is a regular scalar Bregman generator on $[0, 1]$. -/
theorem isRegularBregmanGen_klUnitGen : IsRegularBregmanGen klUnitGen := by
  refine ⟨Real.continuous_mul_log.continuousOn.congr
      (fun r hr ↦ klUnitGen_eq_mul_log_of_nonneg hr.1),
    contDiffOn_klUnitGen_Ioi.mono (fun _ hr ↦ hr.1),
    contDiffOn_klUnitGen_Ioi.mono (fun _ hr ↦ hr.1),
    fun r hr ↦ by rw [iteratedDeriv_two_klUnitGen hr]; exact inv_pos.mpr hr.1,
    ?_, fun a ha b hb _ ↦ ?_⟩
  · refine ((Real.tendsto_log_nhdsGT_zero.atBot_add (tendsto_const_nhds (x := (1 : ℝ))))).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr using (unitDeriv_klUnitGen hr).symm
  · dsimp only; rw [iteratedDeriv_two_klUnitGen ha, iteratedDeriv_two_klUnitGen hb,
      mul_inv_cancel₀ ha.1.ne', mul_inv_cancel₀ hb.1.ne']

/-- Inverse derivative of `klUnitGen`: for $\tau \le 1$, $e_{U_o}(\tau) = \exp(\tau - 1)$. -/
theorem derivInv_klUnitGen {τ : ℝ} (hτ : τ ≤ 1) : derivInv klUnitGen τ = Real.exp (τ - 1) := by
  have hmem : Real.exp (τ - 1) ∈ Ioc 0 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hu : unitDeriv klUnitGen (Real.exp (τ - 1)) = τ := by
    rw [unitDeriv_klUnitGen hmem, Real.log_exp]; ring
  calc derivInv klUnitGen τ
      = derivInv klUnitGen (unitDeriv klUnitGen (Real.exp (τ - 1))) := by rw [hu]
    _ = Real.exp (τ - 1) := derivInv_unitDeriv isRegularBregmanGen_klUnitGen hmem

/-- Scalar radius parameter of `klUnitGen`: for $D \ge 0$, $R_{U_o}(D) = e^D / (1 + e^D)$. -/
theorem radiusParamScalar_klUnitGen {D : ℝ} (hD : 0 ≤ D) :
    radiusParamScalar klUnitGen D = Real.exp D / (1 + Real.exp D) := by
  have hexp_ge : 1 ≤ Real.exp D := Real.one_le_exp hD
  have hden_pos : 0 < 1 + Real.exp D := by positivity
  let R : ℝ := Real.exp D / (1 + Real.exp D)
  have hR : R ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨by dsimp [R]; rw [div_le_div_iff₀ two_pos hden_pos]; linarith,
     by dsimp [R]; rw [div_lt_one hden_pos]; linarith⟩
  have h1R : 1 - R = 1 / (1 + Real.exp D) := by dsimp [R]; field_simp [hden_pos.ne']; ring
  refine radiusParamScalar_eq isRegularBregmanGen_klUnitGen hR ?_
  rw [unitDeriv_klUnitGen ⟨by linarith [hR.1], hR.2.le⟩,
    unitDeriv_klUnitGen ⟨by linarith [hR.2], by linarith [hR.1]⟩, h1R]
  dsimp only [R]
  rw [Real.log_div (Real.exp_pos D).ne' hden_pos.ne', Real.log_div one_ne_zero hden_pos.ne',
    Real.log_exp, Real.log_one]; ring

/-- Scalar curvature bound of `klUnitGen`: for $R \in (0, 1)$, $\nu_{U_o}(R) = 2$. -/
theorem curvatureBoundScalar_klUnitGen {R : ℝ} (hR : R ∈ Ioo 0 1) :
    curvatureBoundScalar klUnitGen R = 2 := by
  refine le_antisymm (csSup_le ⟨_, mem_image_of_mem _ ⟨hR.1, le_rfl⟩⟩ ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩; dsimp only
    have hr_Ioo : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans_lt hR.2⟩
    have h1r : 1 - r ∈ Ioc 0 1 := ⟨by linarith [hr_Ioo.2], by linarith [hr_Ioo.1]⟩
    rw [unitDeriv_klUnitGen h1r, iteratedDeriv_two_klUnitGen hr_Ioo, mul_inv_cancel₀ hr.1.ne']
    linarith [Real.log_nonpos h1r.1.le h1r.2]
  · have htend : Tendsto (fun r : ℝ ↦ Real.log (1 - r) + 2) (𝓝[>] 0) (𝓝 2) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).add_const 2
    refine le_of_tendsto htend ?_
    filter_upwards [Ioc_mem_nhdsGT hR.1] with r hr
    have hr_Ioo : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans_lt hR.2⟩
    have h1r : 1 - r ∈ Ioc 0 1 := ⟨by linarith [hr_Ioo.2], by linarith [hr_Ioo.1]⟩
    have hle := le_curvatureBoundScalar isRegularBregmanGen_klUnitGen hR hr
    rw [unitDeriv_klUnitGen h1r, iteratedDeriv_two_klUnitGen hr_Ioo,
      mul_inv_cancel₀ hr.1.ne'] at hle; linarith

/-- Explicit Kullback–Leibler divergence formula for $r > 0$ and $r_0 \in (0, 1]$:
$d_{U_o}(r, r_0) = r (\log r - \log r_0) - (r - r_0)$. -/
theorem scalarBregmanReal_klUnitGen_of_pos {r r₀ : ℝ} (hr : 0 < r) (hr₀ : r₀ ∈ Ioc 0 1) :
    scalarBregmanReal klUnitGen r r₀ = r * (Real.log r - Real.log r₀) - (r - r₀) := by
  rw [scalarBregmanReal_def, klUnitGen_of_pos hr, klUnitGen_of_pos hr₀.1,
    unitDeriv_klUnitGen hr₀]; ring

/-- Boundary evaluation $d_{U_o}(0, r_0) = r_0$ for $r_0 \in (0, 1]$. -/
theorem scalarBregmanReal_klUnitGen_zero_left {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 1) :
    scalarBregmanReal klUnitGen 0 r₀ = r₀ := by
  rw [scalarBregmanReal_def, klUnitGen_zero, klUnitGen_of_pos hr₀.1, unitDeriv_klUnitGen hr₀]; ring

/-- Symmetric Fermi–Dirac generator $U_{\mathrm{s}}(r) := U_o(r) + U_o(1 - r)$. -/
@[expose] noncomputable def fermiDiracGen (r : ℝ) : ℝ := klUnitGen r + klUnitGen (1 - r)

/-- Unfolding equation for `fermiDiracGen`. -/
theorem fermiDiracGen_def (r : ℝ) : fermiDiracGen r = klUnitGen r + klUnitGen (1 - r) := rfl

private lemma hasDerivAt_fermiDiracGen_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt fermiDiracGen (Real.log r - Real.log (1 - r)) r := by
  have h1 := hasDerivAt_klUnitGen_of_pos hr.1
  have h2 : HasDerivAt (fun x ↦ klUnitGen (1 - x)) (-(Real.log (1 - r) + 1)) r := by
    simpa [Function.comp_def] using (hasDerivAt_klUnitGen_of_pos (sub_pos.mpr hr.2)).comp r
      ((hasDerivAt_id r).const_sub 1)
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma deriv_fermiDiracGen_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo 0 1) :
    deriv fermiDiracGen r = Real.log r - Real.log (1 - r) :=
  (hasDerivAt_fermiDiracGen_of_mem_Ioo hr).deriv

private lemma iteratedDeriv_two_fermiDiracGen_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo 0 1) :
    iteratedDeriv 2 fermiDiracGen r = r⁻¹ + (1 - r)⁻¹ := by
  have hd_eq : deriv fermiDiracGen =ᶠ[𝓝 r] fun x ↦ Real.log x - Real.log (1 - x) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun _ hx ↦ deriv_fermiDiracGen_of_mem_Ioo hx
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hd_eq]
  have hsub : HasDerivAt (fun x ↦ Real.log (1 - x)) (-(1 - r)⁻¹) r := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (sub_pos.mpr hr.2).ne').comp r ((hasDerivAt_id r).const_sub 1)
  exact ((Real.hasDerivAt_log hr.1.ne').fun_sub hsub).deriv.trans (by ring)

/-- Continuity of the Fermi–Dirac generator on $[0, 1]$. -/
theorem continuousOn_fermiDiracGen : ContinuousOn fermiDiracGen (Icc 0 1) :=
  isRegularBregmanGen_klUnitGen.1.add (isRegularBregmanGen_klUnitGen.1.comp
    (continuousOn_const.sub continuousOn_id) fun _ hr ↦ ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩)

/-- Smoothness (`ContDiffOn ℝ 2`) of the Fermi–Dirac generator on $(0, 1)$. -/
theorem contDiffOn_fermiDiracGen : ContDiffOn ℝ 2 fermiDiracGen (Ioo 0 1) :=
  (contDiffOn_klUnitGen_Ioi.mono fun _ (hr : _ ∈ Ioo 0 1) ↦ hr.1).add
    (contDiffOn_klUnitGen_Ioi.comp (contDiffOn_const.sub contDiffOn_id)
      fun _ (hr : _ ∈ Ioo 0 1) ↦ sub_pos.mpr hr.2)

/-- Strict positivity of the second derivative of `fermiDiracGen` on $(0, 1)$. -/
theorem iteratedDeriv_two_fermiDiracGen_pos :
    ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 fermiDiracGen r := fun r hr ↦ by
  rw [iteratedDeriv_two_fermiDiracGen_of_mem_Ioo hr]
  exact add_pos (inv_pos.mpr hr.1) (inv_pos.mpr (sub_pos.mpr hr.2))

/-- Divergence $U_{\mathrm{s}}'(r) \to -\infty$ as $r \downarrow 0$. -/
theorem tendsto_deriv_fermiDiracGen_nhdsGT_zero : Tendsto (deriv fermiDiracGen) (𝓝[>] 0) atBot := by
  have h2 : Tendsto (fun r : ℝ ↦ -Real.log (1 - r)) (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub).neg
  refine (Real.tendsto_log_nhdsGT_zero.atBot_add h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [deriv_fermiDiracGen_of_mem_Ioo hr]; ring

/-- Monotonicity of $r \mapsto r U_{\mathrm{s}}''(r)$ on $(0, 1)$. -/
theorem monotoneOn_mul_iteratedDeriv_two_fermiDiracGen :
    MonotoneOn (fun r ↦ r * iteratedDeriv 2 fermiDiracGen r) (Ioo 0 1) := fun a ha b hb hab ↦ by
  dsimp only
  have heq : ∀ x ∈ Ioo 0 1, x * iteratedDeriv 2 fermiDiracGen x = (1 - x)⁻¹ := fun x hx ↦ by
    rw [iteratedDeriv_two_fermiDiracGen_of_mem_Ioo hx]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']; ring
  rw [heq a ha, heq b hb]; exact inv_anti₀ (sub_pos.mpr hb.2) (sub_le_sub_left hab 1)

/-- The unscaled Fermi–Dirac generator fails to be $C^1$ on $(0, 1]$ because its derivative
diverges to $+\infty$ as $r \uparrow 1$. -/
theorem not_contDiffOn_one_fermiDiracGen_Ioc : ¬ ContDiffOn ℝ 1 fermiDiracGen (Ioc 0 1) := by
  intro hc1
  have hcont := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mp hc1).2 1
    ⟨zero_lt_one, le_rfl⟩
  have hlim_fin := hcont.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self)
  have hlim_top : Tendsto (derivWithin fermiDiracGen (Ioc 0 1)) (𝓝[<] 1) atTop := by
    have h1 : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.continuousAt (x := (1 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun _ (hr : _ < 1) ↦ sub_pos.mpr hr⟩
    have h2 : Tendsto (fun r : ℝ ↦ -Real.log (1 - r)) (𝓝[<] 1) atTop :=
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)).congr fun _ ↦ rfl
    refine (h1.add_atTop h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [← unitDeriv_def, unitDeriv_eq_deriv_of_mem_Ioo hr, deriv_fermiDiracGen_of_mem_Ioo hr]; ring
  exact not_tendsto_nhds_of_tendsto_atTop hlim_top _ hlim_fin

/-- Domain-scaled Fermi–Dirac generator $(U_{\mathrm{s}})_1^a(r) := a U_{\mathrm{s}}(a^{-1} r)$. -/
@[expose] noncomputable def scaledFermiDiracGen (a r : ℝ) : ℝ := a * fermiDiracGen (a⁻¹ * r)

/-- Unfolding equation for `scaledFermiDiracGen`. -/
theorem scaledFermiDiracGen_def (a r : ℝ) : scaledFermiDiracGen a r = a * fermiDiracGen (a⁻¹ * r) :=
  rfl

/-- For every scaling factor $a > 1$, `scaledFermiDiracGen a` is a regular scalar Bregman
generator on $[0, 1]$. -/
theorem isRegularBregmanGen_scaledFermiDiracGen {a : ℝ} (ha : 1 < a) :
    IsRegularBregmanGen (scaledFermiDiracGen a) := by
  have ha_pos : 0 < a := zero_lt_one.trans ha; have hainv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have hainv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha; have hc2 := contDiffOn_fermiDiracGen
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hc2
  have hd2_eq : ∀ t ∈ Ioo 0 1, deriv (deriv fermiDiracGen) t = iteratedDeriv 2 fermiDiracGen t :=
    fun t _ ↦ by rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hL : IsDeformedLogGen (fun t ↦ deriv fermiDiracGen (a⁻¹ * t)) :=
    isDeformedLogGen_comp_inv_mul hc2.2.2
      (fun t ht ↦ by rw [hd2_eq t ht]; exact iteratedDeriv_two_fermiDiracGen_pos t ht)
      tendsto_deriv_fermiDiracGen_nhdsGT_zero
      (fun x hx y hy hxy ↦ by
        dsimp only; rw [hd2_eq x hx, hd2_eq y hy]
        exact monotoneOn_mul_iteratedDeriv_two_fermiDiracGen hx hy hxy) ha
  refine (isRegularBregmanGen_integralGen hL).congr fun r hr ↦ ?_
  exact eqOn_Icc_of_continuousOn_of_hasDerivAt_eq (isRegularBregmanGen_integralGen hL).1
    (continuousOn_const.mul (continuousOn_fermiDiracGen.comp
      (continuousOn_const.mul continuousOn_id) fun x hx ↦
        ⟨mul_nonneg hainv_pos.le hx.1,
         (mul_le_of_le_one_right hainv_pos.le hx.2).trans hainv_lt.le⟩))
    (by simp [fermiDiracGen])
    (fun s hs ↦ ⟨hasDerivAt_integralGen_of_mem_Ioo hL hs, by
      have hmem : a⁻¹ * s ∈ Ioo 0 1 :=
        ⟨mul_pos hainv_pos hs.1, (mul_lt_of_lt_one_right hainv_pos hs.2).trans hainv_lt⟩
      exact (((hasDerivAt_fermiDiracGen_of_mem_Ioo hmem).comp s
        ((hasDerivAt_id s).const_mul a⁻¹)).const_mul a).congr_deriv
          (by rw [deriv_fermiDiracGen_of_mem_Ioo hmem]; field_simp [ha_pos.ne'])⟩) r hr

/-! ### 3. Tsallis $q$-Logarithmic Function -/

/-- The $q$-logarithmic function $\ln_q(t)$, equal to $\log t$ when $q = 1$ (and $t > 0$, guarded
by $0$ for $t \le 0$) and $(t^{1 - q} - 1)/(1 - q)$ when $q \ne 1$. -/
@[expose] noncomputable def qLogReal (q t : ℝ) : ℝ :=
  if q = 1 then (if 0 < t then Real.log t else 0) else (t ^ (1 - q) - 1) / (1 - q)

/-- Unfolding equation for `qLogReal`. -/
theorem qLogReal_def (q t : ℝ) :
    qLogReal q t =
      if q = 1 then (if 0 < t then Real.log t else 0) else (t ^ (1 - q) - 1) / (1 - q) := rfl

private lemma hasDerivAt_qLogReal (q : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (qLogReal q) (t ^ (-q)) t := by
  by_cases hq : q = 1
  · subst hq
    exact ((Real.hasDerivAt_log ht.ne').congr_deriv
      (Real.rpow_neg_one t).symm).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [qLogReal, hs])
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hd : HasDerivAt (fun s ↦ (s ^ (1 - q) - 1) / (1 - q)) (t ^ (-q)) t :=
      (((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl ht.ne')).sub_const 1).div_const
        (1 - q)).congr_deriv
          (by rw [show 1 - q - 1 = -q by ring, mul_comm, mul_div_cancel_right₀ _ h1q])
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [qLogReal, hq])

/-- Integral representation $\ln_q(t) = \int_1^t s^{-q}\,\mathrm{d}s$ for $t > 0$. -/
theorem qLogReal_eq_integral (q : ℝ) {t : ℝ} (ht : 0 < t) :
    qLogReal q t = ∫ s in (1 : ℝ)..t, s ^ (-q) := by
  have hsub : uIcc 1 t ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le (lt_min zero_lt_one ht) hs.1
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-q)) (uIcc 1 t) := fun s hs ↦
    (Real.continuousAt_rpow_const s (-q) (Or.inl (hsub hs).ne')).continuousWithinAt
  have h1 : qLogReal q 1 = 0 := by by_cases hq : q = 1 <;> simp [qLogReal, hq]
  simpa [h1] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_qLogReal q (hsub hs)) hcont.intervalIntegrable).symm

/-- Sharp characterization: $\lim_{t \downarrow 0} \ln_q(t) = -\infty$ holds iff $q \ge 1$. -/
theorem tendsto_qLogReal_nhdsGT_zero_atBot_iff {q : ℝ} :
    Tendsto (qLogReal q) (𝓝[>] 0) atBot ↔ 1 ≤ q := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · refine ⟨fun hbot ↦ absurd hlt.not_ge ?_, fun hle ↦ absurd hle hlt.not_ge⟩
    have h1q : 0 < 1 - q := sub_pos.mpr hlt
    have hrp : Tendsto (fun t : ℝ ↦ t ^ (1 - q)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow h1q.ne'] using
        ((Real.continuous_rpow_const h1q.le).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hfin : Tendsto (qLogReal q) (𝓝[>] 0) (𝓝 (-1 / (1 - q))) :=
      (show Tendsto (fun t ↦ (t ^ (1 - q) - 1) / (1 - q)) (𝓝[>] 0) (𝓝 (-1 / (1 - q))) by
        simpa [zero_sub] using (hrp.sub_const 1).div_const (1 - q)).congr
          fun t ↦ by simp [qLogReal, hlt.ne]
    exact absurd hfin (not_tendsto_nhds_of_tendsto_atBot hbot _)
  · simp only [le_rfl, iff_true]
    exact Real.tendsto_log_nhdsGT_zero.congr'
      (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by simp [qLogReal, ht])
  · refine ⟨fun _ ↦ hgt.le, fun _ ↦ ?_⟩
    have hq1 : 0 < q - 1 := sub_pos.mpr hgt; have h1q : 1 - q < 0 := sub_neg.mpr hgt
    have hrp_pos : Tendsto (fun t : ℝ ↦ t ^ (q - 1)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa [Real.zero_rpow hq1.ne'] using
          ((Real.continuous_rpow_const hq1.le).continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun _ ht ↦ Real.rpow_pos_of_pos ht _⟩
    have hrp_top : Tendsto (fun t : ℝ ↦ t ^ (1 - q) - 1) (𝓝[>] 0) atTop := by
      refine ((tendsto_inv_nhdsGT_zero.comp hrp_pos).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Function.comp_apply, ← Real.rpow_neg ht.le, show -(q - 1) = 1 - q by ring]; ring
    exact (hrp_top.atTop_mul_const_of_neg (inv_lt_zero.mpr h1q)).congr
      fun t ↦ by simp [qLogReal, hgt.ne', div_eq_mul_inv]

/-- Sharp characterization: $t \mapsto t \ln_q'(t)$ is non-decreasing on $(0, 1)$ iff $q \le 1$. -/
theorem monotoneOn_mul_deriv_qLogReal_iff {q : ℝ} :
    MonotoneOn (fun t ↦ t * deriv (qLogReal q) t) (Ioo 0 1) ↔ q ≤ 1 := by
  have heq : ∀ t ∈ Ioo 0 1, t * deriv (qLogReal q) t = t ^ (1 - q) := fun t ht ↦ by
    rw [(hasDerivAt_qLogReal q ht.1).deriv]; nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht.1, sub_eq_add_neg]
  refine ⟨fun hmono ↦ ?_, fun hle a ha b hb hab ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have hle := hmono (a := 1 / 4) ⟨by norm_num, by norm_num⟩
      (b := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
    dsimp only at hle
    rw [heq (1 / 4) ⟨by norm_num, by norm_num⟩, heq (1 / 2) ⟨by norm_num, by norm_num⟩,
      show 1 - q = -(q - 1) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num)] at hle
    have hlt := inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (q - 1))
      (Real.rpow_lt_rpow (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 2) (sub_pos.mpr hgt))
    exact not_le_of_gt hlt hle
  · dsimp only; rw [heq a ha, heq b hb]; exact Real.rpow_le_rpow ha.1.le hab (sub_nonneg.mpr hle)

/-- The $q$-logarithmic function satisfies `IsDeformedLogGen` if and only if $q = 1$. -/
theorem isDeformedLogGen_qLogReal_iff {q : ℝ} : IsDeformedLogGen (qLogReal q) ↔ q = 1 := by
  refine ⟨fun hL ↦ le_antisymm (monotoneOn_mul_deriv_qLogReal_iff.mp hL.2.2.2.2)
    (tendsto_qLogReal_nhdsGT_zero_atBot_iff.mp hL.2.2.2.1), fun hq ↦ ?_⟩
  subst hq
  have heq_Ioc : EqOn Real.log (qLogReal 1) (Ioc 0 1) := fun t ht ↦ by simp [qLogReal, ht.1]
  refine ⟨(Real.continuousOn_log.mono fun _ (ht : _ ∈ Ioc 0 1) ↦ ht.1.ne').congr heq_Ioc.symm,
    (Real.contDiffOn_log.mono fun _ (ht : _ ∈ Ioo 0 1) ↦ ht.1.ne').congr
      (heq_Ioc.mono Ioo_subset_Ioc_self).symm,
    fun t ht ↦ by rw [(hasDerivAt_qLogReal 1 ht.1).deriv]; exact Real.rpow_pos_of_pos ht.1 _,
    tendsto_qLogReal_nhdsGT_zero_atBot_iff.mpr le_rfl,
    monotoneOn_mul_deriv_qLogReal_iff.mpr le_rfl⟩

/-- At $q = 1$, $U_{\ln_1}$ coincides on $[0, 1]$ with $(U_o)_{1, 0, -1}(r) = U_o(r) - r$. -/
theorem integralGen_qLogReal_one_eq_affineGen_klUnitGen :
    ∀ r ∈ Icc 0 1, integralGen (qLogReal 1) r = affineGen klUnitGen 1 0 (-1) r := by
  have hL := isDeformedLogGen_qLogReal_iff.mpr rfl
  exact eqOn_Icc_of_continuousOn_of_hasDerivAt_eq (isRegularBregmanGen_integralGen hL).1
    (isRegularBregmanGen_klUnitGen.affineGen zero_lt_one 0 (-1)).1 (by simp [affineGen])
    fun r hr ↦ ⟨by simpa [qLogReal, hr.1] using hasDerivAt_integralGen_of_mem_Ioo hL hr, by
      have hd := (((hasDerivAt_klUnitGen_of_pos hr.1).const_mul 1).fun_add
        ((hasDerivAt_id r).const_mul (-1))).add_const 0
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by rfl)).congr_deriv (by ring)⟩

/-! ### 4. Upper Incomplete Gamma Power-Logarithm Family $(L_\alpha, \ell_\alpha, U_\alpha)$ -/

/-- Deformed power-logarithmic function $L_\alpha(t) := -\ln_{1 - \alpha}(-\log t)$ on $(0, 1)$,
extended to $t = 1$ by $\alpha^{-1}$ when $\alpha > 0$ and by $0$ elsewhere. -/
@[expose] noncomputable def powerLogGen (α t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then -qLogReal (1 - α) (-Real.log t) else if t = 1 ∧ 0 < α then α⁻¹ else 0

/-- Unfolding equation for `powerLogGen`. -/
theorem powerLogGen_def (α t : ℝ) :
    powerLogGen α t =
      if 0 < t ∧ t < 1 then -qLogReal (1 - α) (-Real.log t)
      else if t = 1 ∧ 0 < α then α⁻¹ else 0 := rfl

/-- At $\alpha = 0$, $L_0(t) = -\log(-\log t)$ for $t \in (0, 1)$. -/
theorem powerLogGen_zero_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 1) :
    powerLogGen 0 t = -Real.log (-Real.log t) := by
  simp [powerLogGen, ht.1, ht.2, qLogReal, neg_pos.mpr (Real.log_neg ht.1 ht.2)]

/-- For $\alpha \ne 0$, $L_\alpha(t) = -(((-\log t)^\alpha - 1) / \alpha)$ for $t \in (0, 1)$. -/
theorem powerLogGen_of_ne_zero_of_mem_Ioo {α t : ℝ} (hα : α ≠ 0) (ht : t ∈ Ioo 0 1) :
    powerLogGen α t = -(((-Real.log t) ^ α - 1) / α) := by
  simp [powerLogGen, ht.1, ht.2, qLogReal, show 1 - α ≠ 1 from fun h ↦ hα (by linarith)]

private lemma powerLogGen_one_right {α : ℝ} (hα : 0 < α) : powerLogGen α 1 = α⁻¹ := by
  simp [powerLogGen, hα]

private lemma hasDerivAt_powerLogGen {α t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (powerLogGen α) (t⁻¹ * (-Real.log t) ^ (α - 1)) t := by
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have h1 : HasDerivAt (fun s ↦ -Real.log s) (-t⁻¹) t :=
    (Real.hasDerivAt_log ht.1.ne').fun_neg
  have h2 : HasDerivAt (fun s ↦ -qLogReal (1 - α) (-Real.log s))
      (-((-Real.log t) ^ (-(1 - α)) * (-t⁻¹))) t := by
    simpa [Function.comp_def] using ((hasDerivAt_qLogReal (1 - α) hlog).comp t h1).fun_neg
  exact (h2.congr_deriv (by rw [show -(1 - α) = α - 1 by ring]; ring)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by simp [powerLogGen, hs.1, hs.2])

/-- Reciprocal derivative identity $(L_\alpha'(t))^{-1} = t (-\log t)^{1 - \alpha}$ on $(0, 1)$. -/
theorem inv_deriv_powerLogGen {α t : ℝ} (ht : t ∈ Ioo 0 1) :
    (deriv (powerLogGen α) t)⁻¹ = t * (-Real.log t) ^ (1 - α) := by
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  rw [(hasDerivAt_powerLogGen ht).deriv, mul_inv, inv_inv, ← Real.rpow_neg hlog.le,
    show -(α - 1) = 1 - α by ring]

/-- Strict positivity $L_\alpha'(t) > 0$ on $(0, 1)$ for all $\alpha \in \mathbb{R}$. -/
theorem deriv_powerLogGen_pos {α t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < deriv (powerLogGen α) t := by
  rw [(hasDerivAt_powerLogGen ht).deriv]
  exact mul_pos (inv_pos.mpr ht.1) (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg ht.1 ht.2)) _)

/-- For $\alpha > 0$, $\lim_{t \uparrow 1} L_\alpha(t) = \alpha^{-1}$. -/
theorem tendsto_powerLogGen_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Tendsto (powerLogGen α) (𝓝[<] 1) (𝓝 α⁻¹) := by
  have hlog0 : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).neg
  have hrp0 : Tendsto (fun t : ℝ ↦ (-Real.log t) ^ α) (𝓝[<] 1) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
      ((Real.continuous_rpow_const hα.le).continuousAt (x := 0)).tendsto.comp hlog0
  have hlim : Tendsto (fun t : ℝ ↦ -(((-Real.log t) ^ α - 1) / α)) (𝓝[<] 1) (𝓝 α⁻¹) := by
    simpa [div_eq_mul_inv] using ((hrp0.sub_const 1).div_const α).neg
  exact hlim.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
    (powerLogGen_of_ne_zero_of_mem_Ioo hα.ne' ht).symm)

/-- Sharp characterization: $\lim_{t \uparrow 1} L_\alpha(t)$ exists in $\mathbb{R}$ iff
$\alpha > 0$. -/
theorem exists_tendsto_powerLogGen_nhdsLT_one_iff {α : ℝ} :
    (∃ y : ℝ, Tendsto (powerLogGen α) (𝓝[<] 1) (𝓝 y)) ↔ 0 < α := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hα ↦ ⟨α⁻¹, tendsto_powerLogGen_nhdsLT_one hα⟩⟩
  by_contra hle; push Not at hle
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [Function.comp_def] using ((Real.continuous_exp.comp continuous_neg).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun u (hu : 0 < u) ↦
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  have htop : Tendsto (fun u : ℝ ↦ powerLogGen α (Real.exp (-u))) (𝓝[>] 0) atTop := by
    have hbot := tendsto_qLogReal_nhdsGT_zero_atBot_iff (q := 1 - α).mpr (by linarith)
    refine (tendsto_neg_atBot_atTop.comp hbot).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hmem : Real.exp (-u) ∈ Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    simp [powerLogGen, hmem.1, hmem.2, Real.log_exp]
  exact not_tendsto_nhds_of_tendsto_atTop htop y (hy.comp hexp)

/-- Sharp characterization: $\lim_{t \downarrow 0} L_\alpha(t) = -\infty$ iff $\alpha \ge 0$. -/
theorem tendsto_powerLogGen_nhdsGT_zero_atBot_iff {α : ℝ} :
    Tendsto (powerLogGen α) (𝓝[>] 0) atBot ↔ 0 ≤ α := by
  have hlog_top : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  rcases lt_trichotomy α 0 with hlt | rfl | hgt
  · refine ⟨fun hbot ↦ absurd hlt.not_ge ?_, fun hge ↦ absurd hge hlt.not_ge⟩
    have hrp0 : Tendsto (fun x : ℝ ↦ x ^ α) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hlt)
    have hfin_x : Tendsto (fun x : ℝ ↦ -((x ^ α - 1) / α)) atTop (𝓝 α⁻¹) := by
      simpa [div_eq_mul_inv] using ((hrp0.sub_const 1).div_const α).neg
    have hfin : Tendsto (powerLogGen α) (𝓝[>] 0) (𝓝 α⁻¹) :=
      (hfin_x.comp hlog_top).congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
        (powerLogGen_of_ne_zero_of_mem_Ioo hlt.ne ht).symm)
    exact absurd hfin (not_tendsto_nhds_of_tendsto_atBot hbot _)
  · simp only [le_rfl, iff_true]
    exact (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp hlog_top)).congr'
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
        (powerLogGen_zero_of_mem_Ioo ht).symm)
  · refine ⟨fun _ ↦ hgt.le, fun _ ↦ ?_⟩
    have h1 := ((tendsto_rpow_atTop hgt).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const (inv_pos.mpr hgt)
    have hbot_x : Tendsto (fun x : ℝ ↦ -((x ^ α - 1) / α)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp h1).congr fun _ ↦ by simp [sub_eq_add_neg, div_eq_mul_inv]
    exact (hbot_x.comp hlog_top).congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
      (powerLogGen_of_ne_zero_of_mem_Ioo hgt.ne' ht).symm)

/-- Sharp characterization: $t \mapsto t L_\alpha'(t)$ is non-decreasing on $(0, 1)$ iff
$\alpha \le 1$. -/
theorem monotoneOn_mul_deriv_powerLogGen_iff {α : ℝ} :
    MonotoneOn (fun t ↦ t * deriv (powerLogGen α) t) (Ioo 0 1) ↔ α ≤ 1 := by
  have heq : ∀ t ∈ Ioo 0 1, t * deriv (powerLogGen α) t = (-Real.log t) ^ (α - 1) := fun t ht ↦ by
    rw [(hasDerivAt_powerLogGen ht).deriv, ← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul]
  refine ⟨fun hmono ↦ ?_, fun hle a ha b hb hab ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    let t₁ : ℝ := Real.exp (-2); let t₂ : ℝ := Real.exp (-1)
    have ht₁ : t₁ ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
    have ht₂ : t₂ ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
    have hle := hmono ht₁ ht₂ (Real.exp_lt_exp.mpr (by norm_num)).le
    dsimp only at hle; rw [heq t₁ ht₁, heq t₂ ht₂] at hle
    simp only [t₁, t₂, Real.log_exp, neg_neg, Real.one_rpow] at hle
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hgt)]
  · dsimp only; rw [heq a ha, heq b hb]
    have hlog_b : 0 < -Real.log b := neg_pos.mpr (Real.log_neg hb.1 hb.2)
    have hlog_le : -Real.log b ≤ -Real.log a := neg_le_neg (Real.log_le_log ha.1 hab)
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (hlog_b.le.trans hlog_le),
      Real.rpow_neg hlog_b.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog_b _)
      (Real.rpow_le_rpow hlog_b.le hlog_le (sub_nonneg.mpr hle))

/-- Sharp parameter characterization: `powerLogGen α` satisfies `IsDeformedLogGen` iff
$\alpha \in (0, 1]$. -/
theorem isDeformedLogGen_powerLogGen_iff {α : ℝ} :
    IsDeformedLogGen (powerLogGen α) ↔ α ∈ Ioc 0 1 := by
  refine ⟨fun hL ↦ ⟨?_, monotoneOn_mul_deriv_powerLogGen_iff.mp hL.2.2.2.2⟩, fun hα ↦ ?_⟩
  · refine exists_tendsto_powerLogGen_nhdsLT_one_iff.mp ⟨powerLogGen α 1, ?_⟩
    exact (hL.1 1 ⟨zero_lt_one, le_rfl⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self)
  · have hcont : ContinuousOn (powerLogGen α) (Ioc 0 1) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsLE zero_lt_one, ← insert_Iio,
          nhdsWithin_insert, tendsto_sup, powerLogGen_one_right hα.1]
        exact ⟨(tendsto_pure_nhds (powerLogGen α) 1).trans (by rw [powerLogGen_one_right hα.1]),
          tendsto_powerLogGen_nhdsLT_one hα.1⟩
      · have ht_Ioo : t ∈ Ioo 0 1 := ⟨ht.1, hlt⟩
        have hc_at : ContinuousAt (fun s : ℝ ↦ -(((-Real.log s) ^ α - 1) / α)) t :=
          ((((Real.continuousAt_log ht.1.ne').neg.rpow_const
            (Or.inl (neg_pos.mpr (Real.log_neg ht.1 hlt)).ne')).sub
              continuousAt_const).div_const α).neg
        exact (hc_at.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht_Ioo)
          fun s hs ↦ powerLogGen_of_ne_zero_of_mem_Ioo hα.1.ne' hs)).continuousWithinAt
    have hc1 : ContDiffOn ℝ 1 (powerLogGen α) (Ioo 0 1) :=
      ((((Real.contDiffOn_log.mono fun _ (ht : _ ∈ Ioo 0 1) ↦ ht.1.ne').neg.rpow_const_of_ne
        fun t ht ↦ (neg_pos.mpr (Real.log_neg ht.1 ht.2)).ne').sub contDiffOn_const).div_const
          α).neg.congr fun t ht ↦ powerLogGen_of_ne_zero_of_mem_Ioo hα.1.ne' ht
    exact ⟨hcont, hc1, fun _ ht ↦ deriv_powerLogGen_pos ht,
      tendsto_powerLogGen_nhdsGT_zero_atBot_iff.mpr hα.1.le,
      monotoneOn_mul_deriv_powerLogGen_iff.mpr hα.2⟩

/-- At $\alpha = 1$, the primitive generator $U_{L_1}$ coincides on $[0, 1]$ with `klUnitGen`. -/
theorem integralGen_powerLogGen_one :
    ∀ r ∈ Icc 0 1, integralGen (powerLogGen 1) r = klUnitGen r := by
  have hL := isDeformedLogGen_powerLogGen_iff.mpr ⟨zero_lt_one, le_rfl⟩
  refine eqOn_Icc_of_continuousOn_of_hasDerivAt_eq
    (isRegularBregmanGen_integralGen hL).1 isRegularBregmanGen_klUnitGen.1 (by simp) fun r hr ↦
      ⟨?_, hasDerivAt_klUnitGen_of_pos hr.1⟩
  refine (hasDerivAt_integralGen_of_mem_Ioo hL hr).congr_deriv ?_
  rw [powerLogGen_of_ne_zero_of_mem_Ioo one_ne_zero hr, Real.rpow_one]; ring

private noncomputable def upperGammaLogAux (α r : ℝ) : ℝ :=
  if 0 < r then Real.upperIncompleteGamma (α + 1) (-Real.log r) else 0

private lemma continuousOn_upperGammaLogAux {α : ℝ} (hα : 0 < α) :
    ContinuousOn (upperGammaLogAux α) (Icc 0 1) := fun r hr ↦ by
  have hs : 0 < α + 1 := by linarith
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have h0 : upperGammaLogAux α 0 = 0 := by simp [upperGammaLogAux]
    rw [ContinuousWithinAt, h0, nhdsWithin_Icc_eq_nhdsGE zero_lt_one, ← insert_Ioi,
      nhdsWithin_insert, tendsto_sup]
    refine ⟨(tendsto_pure_nhds (upperGammaLogAux α) 0).trans (by rw [h0]), ?_⟩
    have hlog_top : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact ((Real.tendsto_upperIncompleteGamma_atTop (α + 1)).comp hlog_top).congr'
      (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by simp [upperGammaLogAux, hx])
  · have hc_at : ContinuousAt (fun x : ℝ ↦ Real.upperIncompleteGamma (α + 1) (-Real.log x)) r :=
      (Real.continuous_upperIncompleteGamma hs).continuousAt.comp
        (Real.continuousAt_log hr_pos.ne').neg
    exact (hc_at.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hr_pos)
      fun x (hx : 0 < x) ↦ by simp [upperGammaLogAux, hx])).continuousWithinAt

private lemma hasDerivAt_upperGammaLogAux {α r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (upperGammaLogAux α) ((-Real.log r) ^ α) r := by
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have h1 : HasDerivAt (fun x ↦ -Real.log x) (-r⁻¹) r := (Real.hasDerivAt_log hr.1.ne').fun_neg
  have hd : HasDerivAt (fun x ↦ Real.upperIncompleteGamma (α + 1) (-Real.log x))
      ((-Real.log r) ^ α) r := by
    refine ((Real.hasDerivAt_upperIncompleteGamma (α + 1) hlog).comp r h1).congr_deriv ?_
    rw [add_sub_cancel_right, neg_neg, Real.exp_log hr.1]; field_simp [hr.1.ne']
  exact hd.congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hr.1) fun x (hx : 0 < x) ↦ by simp [upperGammaLogAux, hx])

/-- Total integral $\int_{(0, 1]} L_\alpha(t)\,\mathrm{d}t = -\Gamma(\alpha + 1)/\alpha +
\alpha^{-1}$ for $\alpha \in (0, 1]$. -/
theorem integral_powerLogGen_Ioc_zero_one {α : ℝ} (hα : α ∈ Ioc 0 1) :
    ∫ t in Ioc 0 1, powerLogGen α t = -Real.Gamma (α + 1) / α + α⁻¹ := by
  have hL := isDeformedLogGen_powerLogGen_iff.mpr hα
  have heq := eqOn_Icc_of_continuousOn_of_hasDerivAt_eq
    (U := integralGen (powerLogGen α)) (V := fun r ↦ -upperGammaLogAux α r / α + α⁻¹ * r)
    (isRegularBregmanGen_integralGen hL).1
    ((((continuousOn_upperGammaLogAux hα.1).neg).div_const α).add
      (continuousOn_const.mul continuousOn_id))
    (by simp [upperGammaLogAux])
    (fun r hr ↦ ⟨hasDerivAt_integralGen_of_mem_Ioo hL hr,
      ((((hasDerivAt_upperGammaLogAux (α := α) hr).neg).div_const α).fun_add
        ((hasDerivAt_id r).const_mul α⁻¹)).congr_deriv
          (by rw [powerLogGen_of_ne_zero_of_mem_Ioo hα.1.ne' hr]; ring)⟩)
    1 ⟨zero_le_one, le_rfl⟩
  rw [← integralGen_def, heq]
  simp [upperGammaLogAux, Real.upperIncompleteGamma_zero_right (by linarith [hα.1] : 0 < α + 1)]

/-- Normalized power-logarithm generator $\ell_\alpha(t) := -(-\log t)^\alpha / \Gamma(\alpha + 1)
+ 1$ for $t \in (0, 1)$, extended by $1$ outside $(0, 1)$. -/
@[expose] noncomputable def normPowerLogGen (α t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then -((-Real.log t) ^ α) / Real.Gamma (α + 1) + 1 else 1

/-- Unfolding equation for `normPowerLogGen`. -/
theorem normPowerLogGen_def (α t : ℝ) :
    normPowerLogGen α t =
      if 0 < t ∧ t < 1 then -((-Real.log t) ^ α) / Real.Gamma (α + 1) + 1 else 1 := rfl

/-- On $(0, 1]$, `normPowerLogGen α` agrees with `normalizedDeformedLog (powerLogGen α)` for
$\alpha \in (0, 1]$. -/
theorem eqOn_normPowerLogGen_normalizedDeformedLog {α : ℝ} (hα : α ∈ Ioc 0 1) :
    EqOn (normPowerLogGen α) (normalizedDeformedLog (powerLogGen α)) (Ioc 0 1) := fun t ht ↦ by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  rw [normalizedDeformedLog_def, powerLogGen_one_right hα.1, integral_powerLogGen_Ioc_zero_one hα]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [powerLogGen_one_right hα.1]
    simp only [normPowerLogGen, lt_self_iff_false, and_false, ↓reduceIte]
    field_simp [hα.1.ne', hG.ne']
  · rw [powerLogGen_of_ne_zero_of_mem_Ioo hα.1.ne' ⟨ht.1, hlt⟩, normPowerLogGen_def,
      ite_eq_left ⟨ht.1, hlt⟩]; field_simp [hα.1.ne', hG.ne']; ring

/-- For $\alpha \in (0, 1]$, `normPowerLogGen α` satisfies `IsDeformedLogGen`. -/
theorem isDeformedLogGen_normPowerLogGen {α : ℝ} (hα : α ∈ Ioc 0 1) :
    IsDeformedLogGen (normPowerLogGen α) :=
  (isDeformedLogGen_normalizedDeformedLog (isDeformedLogGen_powerLogGen_iff.mpr hα)).congr
    (eqOn_normPowerLogGen_normalizedDeformedLog hα).symm

/-- Upper-incomplete-gamma Bregman generator
$U_\alpha(r) := -\Gamma(\alpha + 1)^{-1} \Gamma(\alpha + 1, -\log r) + r$ on $(0, 1]$, extended by
$0$ outside $(0, 1]$. -/
@[expose] noncomputable def incompleteGammaGen (α r : ℝ) : ℝ :=
  if 0 < r ∧ r ≤ 1 then
    -(Real.Gamma (α + 1))⁻¹ * Real.upperIncompleteGamma (α + 1) (-Real.log r) + r else 0

/-- Unfolding equation for `incompleteGammaGen`. -/
theorem incompleteGammaGen_def (α r : ℝ) :
    incompleteGammaGen α r =
      if 0 < r ∧ r ≤ 1 then
        -(Real.Gamma (α + 1))⁻¹ * Real.upperIncompleteGamma (α + 1) (-Real.log r) + r else 0 := rfl

private lemma incompleteGammaGen_eq_aux {α r : ℝ} (hr : r ∈ Icc 0 1) :
    incompleteGammaGen α r = -(Real.Gamma (α + 1))⁻¹ * upperGammaLogAux α r + r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · simp [incompleteGammaGen, upperGammaLogAux]
  · simp [incompleteGammaGen, upperGammaLogAux, hpos, hr.2]

/-- For $\alpha \in (0, 1]$ and $r \in [0, 1]$, `incompleteGammaGen α r` equals
`integralGen (normPowerLogGen α) r`. -/
theorem incompleteGammaGen_eq_integralGen {α : ℝ} (hα : α ∈ Ioc 0 1) :
    ∀ r ∈ Icc 0 1, incompleteGammaGen α r = integralGen (normPowerLogGen α) r := by
  have hℓ := isDeformedLogGen_normPowerLogGen hα; intro r hr; rw [incompleteGammaGen_eq_aux hr]
  exact eqOn_Icc_of_continuousOn_of_hasDerivAt_eq
    (U := fun s ↦ -(Real.Gamma (α + 1))⁻¹ * upperGammaLogAux α s + s)
    (V := integralGen (normPowerLogGen α))
    ((continuousOn_const.mul (continuousOn_upperGammaLogAux hα.1)).add continuousOn_id)
    (isRegularBregmanGen_integralGen hℓ).1 (by simp [upperGammaLogAux])
    (fun s hs ↦ ⟨(((hasDerivAt_upperGammaLogAux (α := α) hs).const_mul
      (-(Real.Gamma (α + 1))⁻¹)).fun_add (hasDerivAt_id s)).congr_deriv
        (by simp [normPowerLogGen, hs.1, hs.2, div_eq_inv_mul]),
      hasDerivAt_integralGen_of_mem_Ioo hℓ hs⟩) r hr

/-- For every $\alpha \in (0, 1]$, `incompleteGammaGen α` is a regular scalar Bregman generator. -/
theorem isRegularBregmanGen_incompleteGammaGen {α : ℝ} (hα : α ∈ Ioc 0 1) :
    IsRegularBregmanGen (incompleteGammaGen α) :=
  (isRegularBregmanGen_integralGen (isDeformedLogGen_normPowerLogGen hα)).congr
    fun r hr ↦ (incompleteGammaGen_eq_integralGen hα r hr).symm

/-- For every $\alpha \in (0, 1]$, $U_\alpha(0) = 0$, $U_\alpha(1) = 0$, and $U_\alpha'(1) = 1$. -/
theorem incompleteGammaGen_normalized {α : ℝ} (hα : α ∈ Ioc 0 1) :
    incompleteGammaGen α 0 = 0 ∧ incompleteGammaGen α 1 = 0 ∧
      unitDeriv (incompleteGammaGen α) 1 = 1 := by
  have hnorm := integralGen_normalizedDeformedLog_normalized
    (isDeformedLogGen_powerLogGen_iff.mpr hα)
  have heq_Icc : EqOn (incompleteGammaGen α)
      (integralGen (normalizedDeformedLog (powerLogGen α))) (Icc 0 1) := fun r hr ↦
    (incompleteGammaGen_eq_integralGen hα r hr).trans
      (integralGen_congr (eqOn_normPowerLogGen_normalizedDeformedLog hα) hr)
  refine ⟨by rw [heq_Icc ⟨le_rfl, zero_le_one⟩, hnorm.1],
    by rw [heq_Icc ⟨zero_le_one, le_rfl⟩, hnorm.2.1], ?_⟩
  rw [unitDeriv_def, derivWithin_congr (heq_Icc.mono Ioc_subset_Icc_self)
    (heq_Icc ⟨zero_le_one, le_rfl⟩), ← unitDeriv_def, hnorm.2.2]

/-- At $\alpha = 1$, `incompleteGammaGen 1` coincides on $[0, 1]$ with `klUnitGen`. -/
theorem incompleteGammaGen_one_eq_klUnitGen :
    ∀ r ∈ Icc 0 1, incompleteGammaGen 1 r = klUnitGen r := fun r hr ↦ by
  rcases eq_or_lt_of_le hr.1 with rfl | hpos; · simp [incompleteGammaGen]
  · have hlog_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hpos.le hr.2)
    have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hug : Real.upperIncompleteGamma (1 + 1) (-Real.log r) = (1 - Real.log r) * r := by
      rw [Real.upperIncompleteGamma_add_one zero_lt_one hlog_nn,
        Real.upperIncompleteGamma_one_left hlog_nn, Real.rpow_one, neg_neg, Real.exp_log hpos]; ring
    rw [incompleteGammaGen_def, ite_eq_left ⟨hpos, hr.2⟩, klUnitGen_of_pos hpos, hG2, hug]; ring

/-- Explicit inverse derivative of `incompleteGammaGen α` for $\alpha \in (0, 1]$ and $\tau \le 1$:
$e_{U_\alpha}(\tau) = \exp(-(-\Gamma(\alpha + 1)(\tau - 1))^{\alpha^{-1}})$. -/
theorem derivInv_incompleteGammaGen {α : ℝ} (hα : α ∈ Ioc 0 1) {τ : ℝ} (hτ : τ ≤ 1) :
    derivInv (incompleteGammaGen α) τ =
      Real.exp (-((-Real.Gamma (α + 1) * (τ - 1)) ^ α⁻¹)) := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.1])
  have hU := isRegularBregmanGen_incompleteGammaGen hα
  have hℓ := isDeformedLogGen_normPowerLogGen hα
  let y : ℝ := -Real.Gamma (α + 1) * (τ - 1); have hy_nn : 0 ≤ y := by dsimp [y]; nlinarith
  let r : ℝ := Real.exp (-(y ^ α⁻¹))
  have hr_Ioc : r ∈ Ioc 0 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hy_nn _))⟩
  have hud_eq : unitDeriv (incompleteGammaGen α) r = normPowerLogGen α r := by
    have heq_Ioc : EqOn (incompleteGammaGen α) (integralGen (normPowerLogGen α)) (Ioc 0 1) :=
      fun s hs ↦ incompleteGammaGen_eq_integralGen hα s (Ioc_subset_Icc_self hs)
    rw [unitDeriv_def, derivWithin_congr heq_Ioc (heq_Ioc hr_Ioc), ← unitDeriv_def,
      unitDeriv_integralGen hℓ hr_Ioc]
  have hud_val : unitDeriv (incompleteGammaGen α) r = τ := by
    rw [hud_eq]; rcases eq_or_lt_of_le hτ with rfl | hτ_lt
    · have hr1 : r = 1 := by
        dsimp [r, y]; rw [sub_self, mul_zero, Real.zero_rpow (inv_pos.mpr hα.1).ne', neg_zero,
          Real.exp_zero]
      simp [normPowerLogGen, hr1]
    · have hy_pos : 0 < y := by dsimp [y]; nlinarith
      have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (Real.rpow_pos_of_pos hy_pos _))
      rw [normPowerLogGen_def, ite_eq_left ⟨hr_Ioc.1, hr_lt⟩]
      have hlog_r : -Real.log r = y ^ α⁻¹ := by dsimp [r]; rw [Real.log_exp, neg_neg]
      rw [hlog_r, ← Real.rpow_mul hy_nn, inv_mul_cancel₀ hα.1.ne', Real.rpow_one]
      dsimp [y]; field_simp [hG.ne']; ring
  calc derivInv (incompleteGammaGen α) τ
      = derivInv (incompleteGammaGen α) (unitDeriv (incompleteGammaGen α) r) := by rw [hud_val]
    _ = r := derivInv_unitDeriv hU hr_Ioc

/-! ### 5. Complementary Error Function Generator $(H, W_1^a)$ -/

/-- Rescaled complementary error function $\tau \mapsto \frac{1}{2} \mathrm{erfc}(-\tau / 2)$. -/
@[expose] noncomputable def erfcHalf (τ : ℝ) : ℝ := TauCeti.Real.erfc (-τ / 2) / 2

/-- Unfolding equation for `erfcHalf`. -/
theorem erfcHalf_def (τ : ℝ) : erfcHalf τ = TauCeti.Real.erfc (-τ / 2) / 2 := rfl

/-- Tail integral $\frac{1}{2} \mathrm{erfc}(-\tau / 2) = \pi^{-1/2} \int_{-\tau / 2}^\infty
e^{-\sigma^2}\,\mathrm{d}\sigma$. -/
theorem erfcHalf_eq_integral (τ : ℝ) :
    erfcHalf τ = (Real.sqrt Real.pi)⁻¹ * ∫ σ in Ioi (-τ / 2), Real.exp (-σ ^ 2) := by
  rw [TauCeti.Real.integral_Ioi_exp_neg_sq, erfcHalf_def]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Left-tail limit $\lim_{\tau \to -\infty} \mathrm{erfcHalf}(\tau) = 0$. -/
theorem tendsto_erfcHalf_atBot : Tendsto erfcHalf atBot (𝓝 0) := by
  have h1 : Tendsto (fun τ : ℝ ↦ -τ / 2) atBot atTop := by
    simpa [div_eq_mul_inv] using
      tendsto_neg_atBot_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have h2 : Tendsto (fun τ : ℝ ↦ TauCeti.Real.erfc (-τ / 2) / 2) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (TauCeti.Real.tendsto_erfc_atTop.comp h1).div_const 2
  exact h2

/-- Right-tail limit $\lim_{\tau \to +\infty} \mathrm{erfcHalf}(\tau) = 1$. -/
theorem tendsto_erfcHalf_atTop : Tendsto erfcHalf atTop (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℝ ↦ -τ / 2) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)).congr
      fun _ ↦ by dsimp only [id]; ring
  have h2 : Tendsto (fun τ : ℝ ↦ TauCeti.Real.erfc (-τ / 2) / 2) atTop (𝓝 (2 / 2)) :=
    (TauCeti.Real.tendsto_erfc_atBot.comp h1).div_const 2
  norm_num at h2; exact h2

private lemma sqrt_four_mul_pi : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Pointwise `HasDerivAt` formula $\frac{\mathrm{d}}{\mathrm{d}\tau} \mathrm{erfcHalf}(\tau) =
(4\pi)^{-1/2} e^{-\tau^2 / 4}$. -/
theorem hasDerivAt_erfcHalf (τ : ℝ) :
    HasDerivAt erfcHalf ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 4)) τ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) τ := by
    simpa [neg_div] using ((hasDerivAt_id τ).neg).div_const 2
  refine (((TauCeti.Real.hasDerivAt_erfc (-τ / 2)).comp τ hlin).div_const 2).congr_deriv ?_
  rw [sqrt_four_mul_pi, show -(-τ / 2) ^ 2 = -τ ^ 2 / 4 by ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Derivative formula $\mathrm{erfcHalf}'(\tau) = (4\pi)^{-1/2} e^{-\tau^2 / 4}$. -/
theorem deriv_erfcHalf (τ : ℝ) :
    deriv erfcHalf τ = (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 4) :=
  (hasDerivAt_erfcHalf τ).deriv

/-- Inverse complementary error function generator $H(t) := 2\,\mathrm{erfInv}(2t - 1)$ on
$(0, 1)$, inverse to `erfcHalf`. -/
@[expose] noncomputable def erfcInvGen (t : ℝ) : ℝ := 2 * Real.erfInv (2 * t - 1)

/-- Unfolding equation for `erfcInvGen`. -/
theorem erfcInvGen_def (t : ℝ) : erfcInvGen t = 2 * Real.erfInv (2 * t - 1) := rfl

/-- Right-inverse identity $\mathrm{erfcHalf}(H(t)) = t$ for $t \in (0, 1)$. -/
theorem erfcHalf_erfcInvGen {t : ℝ} (ht : t ∈ Ioo 0 1) : erfcHalf (erfcInvGen t) = t := by
  have hy : 2 * t - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [erfcHalf_def, erfcInvGen_def, show -(2 * Real.erfInv (2 * t - 1)) / 2 =
      -Real.erfInv (2 * t - 1) by ring,
    TauCeti.Real.erfc_def, TauCeti.Real.erf_neg, Real.erf_erfInv hy]; ring

/-- Left-inverse identity $H(\mathrm{erfcHalf}(\tau)) = \tau$ for all $\tau \in \mathbb{R}$. -/
@[simp] theorem erfcInvGen_erfcHalf (τ : ℝ) : erfcInvGen (erfcHalf τ) = τ := by
  have h1 : 2 * erfcHalf τ - 1 = TauCeti.Real.erf (τ / 2) := by
    rw [erfcHalf_def, TauCeti.Real.erfc_def, show -τ / 2 = -(τ / 2) by ring,
      TauCeti.Real.erf_neg]; ring
  rw [erfcInvGen_def, h1, Real.erfInv_erf]; ring

private lemma hasDerivAt_erfcInvGen {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt erfcInvGen (Real.sqrt (4 * Real.pi) * Real.exp (erfcInvGen t ^ 2 / 4)) t := by
  have hy : 2 * t - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  refine (((Real.hasDerivAt_erfInv hy).comp t hlin).const_mul 2).congr_deriv ?_
  rw [sqrt_four_mul_pi, erfcInvGen_def, show (2 * Real.erfInv (2 * t - 1)) ^ 2 / 4 =
      Real.erfInv (2 * t - 1) ^ 2 by ring]; ring

/-- First derivative $H'(t) = \sqrt{4\pi} \exp(H(t)^2 / 4)$ for $t \in (0, 1)$. -/
theorem deriv_erfcInvGen {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv erfcInvGen t = Real.sqrt (4 * Real.pi) * Real.exp (erfcInvGen t ^ 2 / 4) :=
  (hasDerivAt_erfcInvGen ht).deriv

/-- Smoothness $H \in C^\infty((0, 1))$ of `erfcInvGen`. -/
theorem contDiffOn_erfcInvGen : ContDiffOn ℝ ∞ erfcInvGen (Ioo 0 1) := by
  refine contDiffOn_infty.mpr fun n ↦ ?_
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (continuousOn_const.mul (Real.continuousOn_erfInv.comp
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht ↦ (hasDerivAt_erfcInvGen ht).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      (contDiffOn_const.mul (((ih.pow 2).div_const 4).exp)).congr fun t ht ↦ deriv_erfcInvGen ht⟩

/-- Boundary divergence $\lim_{t \downarrow 0} H(t) = -\infty$. -/
theorem tendsto_erfcInvGen_nhdsGT_zero : Tendsto erfcInvGen (𝓝[>] 0) atBot := by
  have hlin : Tendsto (fun t : ℝ ↦ 2 * t - 1) (𝓝[>] 0) (𝓝[>] (-1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul 2).sub_const 1,
      Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ mem_Ioi.mpr (by linarith)⟩
  exact ((Real.tendsto_erfInv_nhdsGT_neg_one.comp hlin).const_mul_atBot two_pos).congr fun _ ↦ rfl

/-- Boundary divergence $\lim_{t \uparrow 1} H(t) = +\infty$. -/
theorem tendsto_erfcInvGen_nhdsLT_one : Tendsto erfcInvGen (𝓝[<] 1) atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ 2 * t - 1) (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h1 : Tendsto (fun t : ℝ ↦ 2 * t - 1) (𝓝[<] 1) (𝓝 (2 * 1 - 1)) :=
        (((continuous_id.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul 2).sub_const 1
      norm_num at h1; exact h1,
      Eventually.mono self_mem_nhdsWithin fun t (ht : t < 1) ↦ mem_Iio.mpr (by linarith)⟩
  exact ((Real.tendsto_erfInv_nhdsLT_one.comp hlin).const_mul_atTop two_pos).congr fun _ ↦ rfl

/-- `erfcInvGen` fails to be continuous within $(0, 1]$ at $t = 1$. -/
theorem not_continuousWithinAt_erfcInvGen_Ioc_one :
    ¬ ContinuousWithinAt erfcInvGen (Ioc 0 1) 1 := fun hc ↦
  not_tendsto_nhds_of_tendsto_atTop tendsto_erfcInvGen_nhdsLT_one (erfcInvGen 1)
    (hc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self))

private lemma hasDerivAt_deriv_erfcInvGen {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (deriv erfcInvGen) (erfcInvGen t / 2 * deriv erfcInvGen t ^ 2) t := by
  have hd_inner : HasDerivAt (fun s : ℝ ↦ erfcInvGen s ^ 2 / 4)
      (2 * erfcInvGen t * deriv erfcInvGen t / 4) t := by
    have h1 := ((hasDerivAt_erfcInvGen ht).pow 2).div_const 4
    rwa [← deriv_erfcInvGen ht, pow_one] at h1
  have hd_exp : HasDerivAt (fun s ↦ Real.sqrt (4 * Real.pi) * Real.exp (erfcInvGen s ^ 2 / 4))
      (erfcInvGen t / 2 * deriv erfcInvGen t ^ 2) t := by
    refine ((hd_inner.exp).const_mul (Real.sqrt (4 * Real.pi))).congr_deriv ?_
    have hform := deriv_erfcInvGen ht
    linear_combination erfcInvGen t / 2 * deriv erfcInvGen t * hform.symm
  exact hd_exp.congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ deriv_erfcInvGen hs)

/-- Second derivative $H''(t) = \frac{1}{2} H(t) H'(t)^2$ for $t \in (0, 1)$. -/
theorem iteratedDeriv_two_erfcInvGen {t : ℝ} (ht : t ∈ Ioo 0 1) :
    iteratedDeriv 2 erfcInvGen t = erfcInvGen t / 2 * deriv erfcInvGen t ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_erfcInvGen ht).deriv

/-- Derivative identity $(t H'(t))' = H'(t) (1 + \frac{t H(t)}{2} H'(t))$ for $t \in (0, 1)$. -/
theorem deriv_mul_deriv_erfcInvGen {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (fun s ↦ s * deriv erfcInvGen s) t =
      deriv erfcInvGen t * (1 + t * erfcInvGen t / 2 * deriv erfcInvGen t) :=
  ((hasDerivAt_id' t).fun_mul (hasDerivAt_deriv_erfcInvGen ht)).deriv.trans (by ring)

private lemma erfcInvGen_ratio_eq_at_erfcHalf (x : ℝ) :
    let t := erfcHalf (-2 * x)
    t * erfcInvGen t / 2 * deriv erfcInvGen t =
      -Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x := by
  intro t
  have ht : t ∈ Ioo 0 1 := by
    dsimp [t]; rw [erfcHalf_def, show -(-2 * x) / 2 = x by ring]
    exact ⟨div_pos (TauCeti.Real.erfc_pos x) two_pos,
      (div_lt_one two_pos).mpr (TauCeti.Real.erfc_lt_two x)⟩
  rw [deriv_erfcInvGen ht, show erfcInvGen t = -2 * x from erfcInvGen_erfcHalf (-2 * x),
    sqrt_four_mul_pi]; dsimp [t]
  rw [erfcHalf_def, show -(-2 * x) / 2 = x by ring, show (-2 * x) ^ 2 / 4 = x ^ 2 by ring]; ring

private lemma neg_one_lt_erfc_mills_term (x : ℝ) :
    -1 < -Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x := by
  have h := TauCeti.Real.two_mul_lt_neg_deriv_log_erfc_div_two x
  rw [TauCeti.Real.deriv_log_erfc_div_two, neg_div, neg_neg] at h
  have herfc : 0 < TauCeti.Real.erfc x := TauCeti.Real.erfc_pos x
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [lt_div_iff₀ herfc] at h
  have hmul := mul_lt_mul_of_pos_left h (mul_pos (half_pos hpi) (Real.exp_pos (x ^ 2)))
  have hrhs : Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
      (2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) = 1 := by
    rw [mul_comm (2 / Real.sqrt Real.pi), mul_assoc, ← mul_assoc (Real.exp (x ^ 2)),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; field_simp [hpi.ne']
  rw [hrhs] at hmul
  linarith [show Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * (2 * x * TauCeti.Real.erfc x) =
    Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x by ring]

/-- Sharp infimum and right-hand limit of $\frac{t H(t)}{2} H'(t)$ on $(0, 1)$:
$\inf_{t \in (0, 1)} \frac{t H(t)}{2} H'(t) = \lim_{t \downarrow 0} \frac{t H(t)}{2} H'(t) = -1$. -/
theorem sInf_and_tendsto_erfcInvGen_ratio :
    sInf ((fun t ↦ t * erfcInvGen t / 2 * deriv erfcInvGen t) '' Ioo 0 1) = -1 ∧
      Tendsto (fun t ↦ t * erfcInvGen t / 2 * deriv erfcInvGen t) (𝓝[>] 0) (𝓝 (-1)) := by
  let φ : ℝ → ℝ := fun t ↦ t * erfcInvGen t / 2 * deriv erfcInvGen t
  let ψ : ℝ → ℝ := fun x ↦ -Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x
  have hφ_eq : ∀ t ∈ Ioo 0 1, φ t = ψ (-erfcInvGen t / 2) := fun t ht ↦ by
    have ht_eq : t = erfcHalf (-2 * (-erfcInvGen t / 2)) := by
      rw [show -2 * (-erfcInvGen t / 2) = erfcInvGen t by ring, erfcHalf_erfcInvGen ht]
    change t * erfcInvGen t / 2 * deriv erfcInvGen t = _; conv_lhs => rw [ht_eq]
    exact erfcInvGen_ratio_eq_at_erfcHalf (-erfcInvGen t / 2)
  have hψ_tend : Tendsto ψ atTop (𝓝 (-1)) := by
    have hupper : Tendsto (fun x : ℝ ↦ -1 + 1 / (2 * x ^ 2)) atTop (𝓝 (-1)) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 / (2 * x ^ 2)) atTop (𝓝 0) :=
        (((tendsto_pow_atTop (n := 2) (by norm_num)).inv_tendsto_atTop.const_mul
          (2⁻¹ : ℝ)).congr fun x ↦ by dsimp only [Pi.inv_apply]; ring).trans (by norm_num)
      simpa only [add_zero] using h0.const_add (-1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun x ↦ (neg_one_lt_erfc_mills_term x).le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hlow := TauCeti.Real.erfcAsympSum_even_lt_erfc 1 hx
    simp only [Nat.reduceMul, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, TauCeti.Real.erfcAsympCoeff_zero,
      mul_zero, div_one, pow_one, TauCeti.Real.erfcAsympCoeff_succ, one_mul, Nat.cast_zero] at hlow
    have hmul := mul_lt_mul_of_pos_left hlow (mul_pos (mul_pos hpi hx) (Real.exp_pos (x ^ 2)))
    have hlhs : Real.sqrt Real.pi * x * Real.exp (x ^ 2) *
        (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) *
          (1 + -1 * ((1 * (2 * 0 + 1) / 2) / x ^ 2))) = 1 - 1 / (2 * x ^ 2) := by
      rw [Real.exp_neg]; field_simp [hpi.ne', hx.ne', (Real.exp_pos (x ^ 2)).ne']; ring
    have hmul' : 1 - 1 / (2 * x ^ 2) <
        Real.sqrt Real.pi * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x := by
      convert hmul using 1; rw [← hlhs]; ring
    dsimp [ψ]; linarith
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 (-1)) := by
    have h_x_top : Tendsto (fun t : ℝ ↦ -erfcInvGen t / 2) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_neg_atBot_atTop.comp tendsto_erfcInvGen_nhdsGT_zero).atTop_mul_const
          (by norm_num : (0 : ℝ) < 2⁻¹)
    exact (hψ_tend.comp h_x_top).congr'
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hφ_eq t ht).symm)
  refine ⟨le_antisymm ?_ ?_, hφ_tend⟩
  · have hbdd : BddBelow (φ '' Ioo 0 1) :=
      ⟨-1, by rintro _ ⟨t, ht, rfl⟩; rw [hφ_eq t ht]; exact (neg_one_lt_erfc_mills_term _).le⟩
    refine ge_of_tendsto hφ_tend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact csInf_le hbdd (mem_image_of_mem φ ht)
  · refine le_csInf ⟨φ (1 / 2), mem_image_of_mem φ ⟨by norm_num, by norm_num⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; change -1 ≤ φ t; rw [hφ_eq t ht]; exact (neg_one_lt_erfc_mills_term _).le

/-- Monotonicity of $t \mapsto t H'(t)$ on $(0, 1)$. -/
theorem monotoneOn_mul_deriv_erfcInvGen :
    MonotoneOn (fun t ↦ t * deriv erfcInvGen t) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun t ↦ t * deriv erfcInvGen t) (Ioo 0 1) :=
    continuousOn_id.mul (((contDiffOn_const.mul
      (((contDiffOn_erfcInvGen.pow 2).div_const 4).exp)).continuousOn).congr
        fun t ht ↦ deriv_erfcInvGen ht)
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) hcont
    (fun t ht ↦ by
      rw [interior_Ioo] at ht
      exact ((hasDerivAt_id t).fun_mul
        (hasDerivAt_deriv_erfcInvGen ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioo] at ht; rw [deriv_mul_deriv_erfcInvGen ht]
  have hd_pos : 0 < deriv erfcInvGen t := by rw [deriv_erfcInvGen ht]; positivity
  have hge : -1 ≤ t * erfcInvGen t / 2 * deriv erfcInvGen t := by
    have ht_eq : t = erfcHalf (-2 * (-erfcInvGen t / 2)) := by
      rw [show -2 * (-erfcInvGen t / 2) = erfcInvGen t by ring, erfcHalf_erfcInvGen ht]
    conv_rhs => rw [ht_eq]; rw [erfcInvGen_ratio_eq_at_erfcHalf]
    exact (neg_one_lt_erfc_mills_term _).le
  exact mul_nonneg hd_pos.le (by linarith)

/-- Domain-scaled complementary-error-function Bregman generator
$W_1^a(r) := \int_{(0, r]} H(a^{-1} t)\,\mathrm{d}t$. -/
@[expose] noncomputable def scaledErfcGen (a r : ℝ) : ℝ :=
  integralGen (fun t ↦ erfcInvGen (a⁻¹ * t)) r

/-- Unfolding equation for `scaledErfcGen`. -/
theorem scaledErfcGen_def (a r : ℝ) :
    scaledErfcGen a r = integralGen (fun t ↦ erfcInvGen (a⁻¹ * t)) r := rfl

/-- For every scaling factor $a > 1$, `scaledErfcGen a` is a regular scalar Bregman generator. -/
theorem isRegularBregmanGen_scaledErfcGen {a : ℝ} (ha : 1 < a) :
    IsRegularBregmanGen (scaledErfcGen a) :=
  isRegularBregmanGen_integralGen_comp_inv_mul (contDiffOn_erfcInvGen.of_le (by simp))
    (fun t ht ↦ by rw [deriv_erfcInvGen ht]; positivity)
    tendsto_erfcInvGen_nhdsGT_zero monotoneOn_mul_deriv_erfcInvGen ha

end Papers.arxiv_2309_11666
