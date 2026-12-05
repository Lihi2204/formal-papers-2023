module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.TrafficMass
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Section 3 (Part II): Transversal Trace Continuity and Lagrangian Mass Conservation

Establishes the transversal Rankine–Hugoniot trace identity, shock-avoidance along Filippov
trajectories, forward Lagrangian mass conservation, and its converse right-trace velocity
characterization for Section 3 of Masoumeh Dashti and Duc-Lam Duong, *Stability of particle
trajectories of scalar conservation laws and applications in Bayesian inverse problems*
(`arXiv:2307.14536v1`, lines 667–885), strictly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.14536».rankineHugoniot_trace_ae_along_trajectory`,
  `Papers.«arxiv-2307.14536».ae_essTraces_eq_along_filippovTrajectory`,
  `Papers.«arxiv-2307.14536».ae_essTraces_eq_along_filippovTrajectory_clamp`.
* `Papers.«arxiv-2307.14536».ae_mem_Icc_prod_of_kruzkov`,
  `Papers.«arxiv-2307.14536».exists_uniform_shifted_ramps`.
* `Papers.«arxiv-2307.14536».lagrangian_mass_conservation_avg`,
  `Papers.«arxiv-2307.14536».ae_flux_eq_deriv_mul_essRightTrace_of_mass_conservation`.

-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### Section 1: Smooth Cutoff Kernels and Transversal Trace Continuity Along Trajectories -/

section TransversalTraces

private lemma contDiff_continuous_deriv {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) : Continuous (deriv φ) :=
  (h.of_le (by simp)).continuous_deriv le_rfl

private lemma contDiff_hasDerivAt {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (x : ℝ) :
    HasDerivAt φ (deriv φ x) x := ((h.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt

private lemma contDiff_compact_bounds {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcs : HasCompactSupport χ) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ (∀ s, |χ s| ≤ C) ∧ (∀ s, |deriv χ s| ≤ Cd) := by
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hχ.continuous
  obtain ⟨Cd, hCd⟩ := hcs.deriv.exists_bound_of_continuous (contDiff_continuous_deriv hχ)
  exact ⟨max C 0, max Cd 0, le_max_right _ _, le_max_right _ _,
    fun s ↦ (Real.norm_eq_abs _ ▸ hC s).trans (le_max_left _ _),
    fun s ↦ (Real.norm_eq_abs _ ▸ hCd s).trans (le_max_left _ _)⟩

private lemma abs_gt_of_notMem_Icc {R x : ℝ} (hx : x ∉ Icc (-R) R) : R < |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  exact hx.elim (fun h ↦ lt_abs.mpr (Or.inr (by linarith))) (fun h ↦ lt_abs.mpr (Or.inl h))

private lemma exists_antideriv_bump :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, 0 ≤ ψ y) ∧ (∀ y, ψ y ≤ 1) ∧
      (∀ y ≤ -1, ψ y = 0) ∧ (∀ y ≥ 1, ψ y = 1) ∧ tsupport (deriv ψ) ⊆ Ioo (-1) 1 ∧
      (∀ y, 0 ≤ deriv ψ y) ∧ ∫ y : ℝ, deriv ψ y = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := b.normed volume; have hφ_cd : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hφ_ts : tsupport φ ⊆ Ioo (-1) 1 := by
    rw [b.tsupport_normed_eq]; intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy
    change -(1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2 at hy; exact ⟨by linarith, by linarith⟩
  have hφ_int : Integrable φ volume :=
    hφ_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  let ψ : ℝ → ℝ := fun y ↦ ∫ t in (-2 : ℝ)..y, φ t
  have hd : ∀ y, HasDerivAt ψ (φ y) y := fun y ↦ intervalIntegral.integral_hasDerivAt_right
    hφ_int.intervalIntegrable (hφ_cd.continuous.stronglyMeasurableAtFilter _ _)
    hφ_cd.continuous.continuousAt
  have hdeq : deriv ψ = φ := funext fun y ↦ (hd y).deriv
  have hφ0 : ∀ y ∉ Ioo (-1 : ℝ) 1, φ y = 0 := fun _ hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hφ_ts hm)
  have hzero_Icc : ∀ {a b : ℝ}, (∀ t ∈ uIoc a b, t ∉ Ioo (-1 : ℝ) 1) → ∫ t in a..b, φ t = 0 :=
    fun h ↦ (intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ hφ0 t (h t ht))).trans
      intervalIntegral.integral_zero
  have hψ_lo : ∀ y ≤ -1, ψ y = 0 := fun _ _ ↦ hzero_Icc fun _ ht hm ↦ by
    rcases mem_uIoc.mp ht with h | h <;> linarith [h.1, h.2, hm.1, hm.2]
  have hψ_hi : ∀ y ≥ 1, ψ y = 1 := fun y _ ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int.intervalIntegrable (a := -2) (b := 1)) (hφ_int.intervalIntegrable (a := 1) (b := y))
    have ht0 := hzero_Icc (a := 1) (b := y) fun _ ht hm ↦ by
      rcases mem_uIoc.mp ht with h | h <;> linarith [h.1, h.2, hm.1, hm.2]
    have hm1 : ∫ t in (-2 : ℝ)..1, φ t = ∫ t : ℝ, φ t := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      exact fun _ ht ↦ hφ0 _ fun hm ↦ ht ⟨by linarith [hm.1], hm.2.le⟩
    dsimp only [ψ]; linarith [b.integral_normed (μ := volume)]
  have hmono : Monotone ψ := fun u v huv ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int.intervalIntegrable (a := -2) (b := u)) (hφ_int.intervalIntegrable (a := u) (b := v))
    have hnn : 0 ≤ ∫ t in u..v, φ t :=
      intervalIntegral.integral_nonneg huv fun t _ ↦ b.nonneg_normed t
    dsimp only [ψ]; linarith
  refine ⟨ψ, contDiff_infty_iff_deriv.mpr ⟨fun y ↦ (hd y).differentiableAt, hdeq ▸ hφ_cd⟩,
    fun y ↦ (le_or_gt y (-1)).elim (fun h ↦ (hψ_lo y h).ge)
      fun h ↦ (hψ_lo (-1) le_rfl).symm.trans_le (hmono h.le),
    fun y ↦ (le_or_gt 1 y).elim (fun h ↦ (hψ_hi y h).le)
      fun h ↦ (hmono h.le).trans (hψ_hi 1 le_rfl).le,
    hψ_lo, hψ_hi, hdeq ▸ hφ_ts, fun y ↦ hdeq ▸ b.nonneg_normed y, hdeq ▸ b.integral_normed⟩

private lemma tsupport_deriv_affine_subset {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    {p q a b c d : ℝ} (hp : p ≠ 0) (hd_ts : tsupport (deriv ψ) ⊆ Ioo a b)
    (hpre : ∀ y, p * y + q ∈ Ioo a b → y ∈ Ioo c d) :
    tsupport (deriv (fun y ↦ ψ (p * y + q))) ⊆ Ioo c d := by
  have hderiv : deriv (fun y ↦ ψ (p * y + q)) = fun y ↦ p * deriv ψ (p * y + q) :=
    funext fun y ↦ by simpa [Function.comp_def, mul_comm] using ((contDiff_hasDerivAt hψ_cd
      (p * y + q)).comp y (((hasDerivAt_id y).const_mul p).add_const q)).deriv
  rw [hderiv]; refine (closure_minimal (fun y hy ↦ ?_)
    ((isClosed_tsupport _).preimage (by fun_prop))).trans fun y hy ↦ hpre y (hd_ts hy)
  rw [mem_support] at hy; exact subset_tsupport _ (by simpa [hp] using hy)

private lemma contDiff_compactDeriv_bounds {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    {a b : ℝ} (hdψ_ts : tsupport (deriv ψ) ⊆ Ioo a b) :
    ∃ Cdψ : ℝ, ∃ Lψ Ldψ : ℝ≥0, 0 ≤ Cdψ ∧ (∀ y, |deriv ψ y| ≤ Cdψ) ∧
      LipschitzWith Lψ ψ ∧ LipschitzWith Ldψ (deriv ψ) ∧
      Integrable (fun y : ℝ ↦ |deriv ψ y|) volume := by
  have hdψ_cs : HasCompactSupport (deriv ψ) := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc fun _ hy ↦ Ioo_subset_Icc_self (hdψ_ts (subset_tsupport _ hy))
  have lip_of : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport (deriv g) →
      ∃ C : ℝ, ∃ L : ℝ≥0, 0 ≤ C ∧ (∀ y, |deriv g y| ≤ C) ∧ LipschitzWith L g := fun hg hcs ↦ by
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous (contDiff_continuous_deriv hg)
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    refine ⟨max C 0, (max C 0).toNNReal, hC0, fun y ↦ (Real.norm_eq_abs _ ▸ hC y).trans
      (le_max_left _ _), lipschitzWith_of_nnNorm_deriv_le ((hg.of_le (by simp)).differentiable
      one_ne_zero) fun x ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hC0]
    exact (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left _ _)
  obtain ⟨Cdψ, Lψ, hCd0, hbdψ, hLψ⟩ := lip_of hψ_cd hdψ_cs
  obtain ⟨_, Ldψ, _, _, hLdψ⟩ := lip_of (contDiff_infty_iff_deriv.mp hψ_cd).2 hdψ_cs.deriv
  exact ⟨Cdψ, Lψ, Ldψ, hCd0, hbdψ, hLψ, hLdψ,
    (contDiff_continuous_deriv hψ_cd).abs.integrable_of_hasCompactSupport hdψ_cs.abs⟩

private lemma exists_left_right_antideriv_bumps :
    ∃ ψL ψR : ℝ → ℝ, ContDiff ℝ ∞ ψL ∧ ContDiff ℝ ∞ ψR ∧
      (∀ y, 0 ≤ ψL y ∧ ψL y ≤ 1) ∧ (∀ y, 0 ≤ ψR y ∧ ψR y ≤ 1) ∧
      (∀ y ≤ -1, ψL y = 0) ∧ (∀ y ≥ 0, ψL y = 1) ∧
      (∀ y ≤ 0, ψR y = 0) ∧ (∀ y ≥ 1, ψR y = 1) ∧
      tsupport (deriv ψL) ⊆ Ioo (-1) 0 ∧ tsupport (deriv ψR) ⊆ Ioo 0 1 ∧
      (∀ y, 0 ≤ deriv ψL y) ∧ (∀ y, 0 ≤ deriv ψR y) ∧
      (∫ y in Ioo (-1 : ℝ) 0, deriv ψL y = 1) ∧ (∫ y in Ioo (0 : ℝ) 1, deriv ψL y = 0) ∧
      (∫ y in Ioo (-1 : ℝ) 0, deriv ψR y = 0) ∧ (∫ y in Ioo (0 : ℝ) 1, deriv ψR y = 1) := by
  obtain ⟨ψ, hψ_cd, hψ_nn, hψ_le, hψ_lo, hψ_hi, hdψ_ts, hdψ_nn, -⟩ := exists_antideriv_bump
  let ψL : ℝ → ℝ := fun y ↦ ψ (2 * y + 1); let ψR : ℝ → ℝ := fun y ↦ ψ (2 * y - 1)
  have hψL_cd : ContDiff ℝ ∞ ψL :=
    hψ_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hψR_cd : ContDiff ℝ ∞ ψR :=
    hψ_cd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hdψL_ts : tsupport (deriv ψL) ⊆ Ioo (-1) 0 := tsupport_deriv_affine_subset hψ_cd
    (by norm_num) hdψ_ts fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩
  have hdψR_ts : tsupport (deriv ψR) ⊆ Ioo 0 1 := by
    have hpre : (fun y ↦ ψ (2 * y + (-1))) = ψR := by ext y; simp [ψR, sub_eq_add_neg]
    simpa only [hpre] using tsupport_deriv_affine_subset hψ_cd (p := 2) (q := -1) (c := 0)
      (d := 1) (by norm_num) hdψ_ts fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩
  have hd_eq : ∀ q y, deriv (fun u ↦ ψ (2 * u + q)) y = 2 * deriv ψ (2 * y + q) := fun q y ↦ by
    simpa [Function.comp_def, mul_comm] using
      ((contDiff_hasDerivAt hψ_cd _).comp y (((hasDerivAt_id y).const_mul 2).add_const q)).deriv
  have hint_ftc : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {a b : ℝ}, a ≤ b →
      ∫ y in Ioo a b, deriv f y = f b - f a := fun f hf {a b} hab ↦ by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ contDiff_hasDerivAt hf y)
      ((contDiff_continuous_deriv hf).intervalIntegrable _ _)
  refine ⟨ψL, ψR, hψL_cd, hψR_cd, fun _ ↦ ⟨hψ_nn _, hψ_le _⟩, fun _ ↦ ⟨hψ_nn _, hψ_le _⟩,
    fun _ _ ↦ hψ_lo _ (by linarith), fun _ _ ↦ hψ_hi _ (by linarith),
    fun _ _ ↦ hψ_lo _ (by linarith), fun _ _ ↦ hψ_hi _ (by linarith), hdψL_ts, hdψR_ts,
    fun y ↦ (hd_eq 1 y).symm ▸ mul_nonneg zero_le_two (hdψ_nn _),
    fun y ↦ (show deriv ψR y = 2 * deriv ψ (2 * y - 1) by
      simpa only [ψR, sub_eq_add_neg] using hd_eq (-1) y) ▸ mul_nonneg zero_le_two (hdψ_nn _),
    by rw [hint_ftc ψL hψL_cd (by norm_num)]; dsimp [ψL]; norm_num
       rw [hψ_hi 1 le_rfl, hψ_lo (-1) le_rfl]; norm_num,
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hdψL_ts hm).2, hy.1],
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hdψR_ts hm).1, hy.2],
    by rw [hint_ftc ψR hψR_cd zero_le_one]; dsimp [ψR]; norm_num
       rw [hψ_hi 1 le_rfl, hψ_lo (-1) le_rfl]; norm_num⟩

private lemma integrableOn_mul_bdd {g φ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hg : LocallyIntegrable g volume) (hφ_c : Continuous φ) (hφ_bd : ∀ x, |φ x| ≤ 1) :
    IntegrableOn (fun x ↦ g x * φ x) K volume :=
  ((hg.integrableOn_isCompact hK).bdd_mul (hφ_c.aestronglyMeasurable.mono_measure
    Measure.restrict_le_self) (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bd x)
    ).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma ae_slice_Icc {ρ : ℝ → ℝ → ℝ}
    (hρ_lp : MemLp (uncurry ρ) ∞ (volume.restrict (Ioi 0 ×ˢ univ))) {m M : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M) {a b : ℝ} (ha : 0 < a) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      LocallyIntegrable (ρ s) volume ∧ ∀ᵐ x ∂volume, ρ s x ∈ Icc m M :=
  ae_restrict_of_ae_restrict_of_subset (fun _ (hs : _ ∈ Icc a b) ↦ mem_Ioi.mpr (ha.trans_le hs.1))
    (ae_slice_locallyIntegrable_and_mem_Icc hρ_lp hρ_mem)

/-- Integrability on `[a, b]` (`a > 0`) of `s ↦ χ s * ∫ x, f (ρ s x) * deriv ψ₀ x` for bounded
states `ρ` and compactly-supported derivative `deriv ψ₀`. -/
theorem integrableOn_flux_deriv_cutoff {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → ℝ → ℝ}
    (hρ_lp : MemLp (uncurry ρ) ∞ (volume.restrict (Ioi 0 ×ˢ univ))) {m M Cf : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M)
    (hCf : 0 ≤ Cf) (hpt_f : ∀ y ∈ Icc m M, |f y| ≤ Cf) {a b : ℝ} (ha : 0 < a) {χ ψ₀ : ℝ → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hψ₀_cd : ContDiff ℝ ∞ ψ₀)
    {R₀ : ℝ} (hsupp_dψ₀ : ∀ x, R₀ < |x| → deriv ψ₀ x = 0) :
    IntegrableOn (fun s ↦ χ s * ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x) (Icc a b) volume := by
  have hdψ₀_int : Integrable (fun y : ℝ ↦ |deriv ψ₀ y|) volume :=
    (contDiff_continuous_deriv hψ₀_cd).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall 0 R₀)
        fun _ hx ↦ Metric.mem_closedBall.mpr (by
          rw [dist_zero_right, Real.norm_eq_abs]
          exact le_of_not_gt fun h ↦ hx (hsupp_dψ₀ _ h))).abs
  obtain ⟨Cχ, hCχ⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
    (s := Icc a b)
  have hsm : AEStronglyMeasurable (fun s ↦ ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x)
      (volume.restrict (Icc a b)) :=
    (kernel_diff_slice_aestronglyMeasurable hρ_lp hf (contDiff_continuous_deriv hψ₀_cd)
      continuous_zero (z := fun _ ↦ (0 : ℝ)) continuousOn_const ha 0 1).congr
      (Eventually.of_forall fun _ ↦ by simp)
  refine Integrable.mono' (integrableOn_const (C := max Cχ 0 * (Cf * ∫ y : ℝ, |deriv ψ₀ y|))
      isCompact_Icc.measure_lt_top.ne)
    ((hχ_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hsm) ?_
  filter_upwards [ae_slice_Icc hρ_lp hρ_mem (b := b) ha, ae_restrict_mem measurableSet_Icc] with
    s ⟨_, hmem⟩ hs
  have hk := abs_inv_mul_kernel_integral_le (x₀ := 0) (η := 1) hmem hpt_f hCf hdψ₀_int zero_lt_one
  simp only [inv_one, one_mul, sub_zero, div_one] at hk; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((Real.norm_eq_abs _ ▸ hCχ s hs).trans (le_max_left _ _)) hk
    (abs_nonneg _) (le_max_right _ _)

private lemma integrable_kernel_diff_slice {g h ψ₀ ψ : ℝ → ℝ} {m M Ch R₀ σ c η : ℝ}
    (hg_loc : LocallyIntegrable g volume) (hg_mem : ∀ᵐ x ∂volume, g x ∈ Icc m M)
    (hh_cont : Continuous h) (hCh : ∀ y ∈ Icc m M, |h y| ≤ Ch) (hCh0 : 0 ≤ Ch)
    (hψ₀_c : Continuous ψ₀) (hψ_c : Continuous ψ) (hψ₀_bd : ∀ x, |ψ₀ x| ≤ 1)
    (hψ_bd : ∃ Cψ, ∀ y, |ψ y| ≤ Cψ) (hsupp : ∀ x, R₀ < |x| → ψ₀ x + σ * ψ ((x - c) / η) = 0) :
    Integrable (fun x : ℝ ↦ h (g x) * (ψ₀ x + σ * ψ ((x - c) / η))) volume := by
  obtain ⟨Cψ, hCψ⟩ := hψ_bd
  refine ((integrableOn_const (C := Ch * (1 + |σ| * max Cψ 0)) isCompact_Icc.measure_lt_top.ne
    ).integrable_indicator measurableSet_Icc (s := Icc (-R₀) R₀)).mono'
    ((hh_cont.comp_aestronglyMeasurable hg_loc.aestronglyMeasurable).mul (hψ₀_c.add ((hψ_c.comp
      ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ c)).div_const η)
      ).const_mul σ)).aestronglyMeasurable) ?_
  filter_upwards [hg_mem] with x hx; rw [Real.norm_eq_abs]
  by_cases hxS : x ∈ Icc (-R₀) R₀
  · rw [indicator_of_mem hxS, abs_mul]
    have hσψ : |σ * ψ ((x - c) / η)| ≤ |σ| * max Cψ 0 := (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hCψ _).trans (le_max_left _ _)) (abs_nonneg _))
    exact mul_le_mul (hCh _ hx) ((abs_add_le _ _).trans (add_le_add (hψ₀_bd x) hσψ))
      (abs_nonneg _) hCh0
  · simp [hsupp x (abs_gt_of_notMem_Icc hxS), indicator_of_notMem hxS]

private noncomputable def kernelDerivErr (f : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (z ψ : ℝ → ℝ)
    (σ η s : ℝ) : ℝ :=
  σ * η⁻¹ * (∫ x : ℝ, f (ρ s x) * deriv ψ ((x - z s) / η)) -
    σ * η⁻¹ * deriv z s * (∫ x : ℝ, ρ s x * deriv ψ ((x - z s) / η))

private lemma eta_inv_seq_mem_Ioo :
    (∀ k : ℕ, ((k : ℝ) + 2)⁻¹ ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝[>] 0) :=
  ⟨fun k ↦ ⟨inv_pos.mpr (by positivity),
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩,
   tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop,
     Eventually.of_forall fun _ ↦ mem_Ioi.mpr (inv_pos.mpr (by positivity))⟩⟩

private lemma deriv_eq_zero_of_tsupport_Ioo_abs {ψ : ℝ → ℝ} {a b R : ℝ}
    (hsub : tsupport (deriv ψ) ⊆ Ioo a b) (ha : -R ≤ a) (hb : b ≤ R) :
    ∀ x, R < |x| → deriv ψ x = 0 := fun x hx ↦
  image_eq_zero_of_notMem_tsupport fun hm ↦ by
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx; linarith [(hsub hm).1]
    · rw [abs_of_nonneg hp] at hx; linarith [(hsub hm).2]

private lemma ac_deriv_integrableOn {z : ℝ → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hz : ODE.IsAbsolutelyContinuousOn z t₀ T) : IntegrableOn (deriv z) (Icc t₀ T) volume := by
  obtain ⟨v, hv_int, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hz
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp hv_int).congr_fun_ae
    ((ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hv_int hv_rep).mono fun _ h ↦ h.deriv.symm)

private lemma weakSol_kernel_bump_step {f : ℝ → ℝ} (hf : Continuous f) {ρ : ℝ → ℝ → ℝ}
    (hρ : IsScalarWeakSol1D f ρ) {m M B Cf : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M)
    (hB : 0 ≤ B) (hCf : 0 ≤ Cf) (hpt_bd : ∀ y ∈ Icc m M, |y| ≤ B ∧ |f y| ≤ Cf)
    (htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T) {z : ℝ → ℝ}
    (hz : ODE.IsAbsolutelyContinuousOn z t₀ T)
    (hdz_int : IntegrableOn (deriv z) (Icc t₀ T) volume)
    {Rz0 R₀ : ℝ} (hz_bd : ∀ s ∈ Icc t₀ T, |z s| ≤ Rz0) (hR₀ : Rz0 + 2 ≤ R₀)
    {ψ₀ ψ : ℝ → ℝ} (hψ₀_cd : ContDiff ℝ ∞ ψ₀) (hψ₀_bd : ∀ x, |ψ₀ x| ≤ 1)
    (hsupp_dψ₀ : ∀ x, R₀ < |x| → deriv ψ₀ x = 0)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_rg : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hψ_lo : ∀ y ≤ -1, ψ y = 0) (hψ_hi : ∀ y ≥ 1, ψ y = 1)
    (hdψ_ts : tsupport (deriv ψ) ⊆ Ioo (-1) 1) {σ : ℝ} (hσ : |σ| ≤ 1)
    (hsupp : ∀ k : ℕ, ∀ c, |c| ≤ Rz0 + 1 → ∀ x, R₀ < |x| →
      ψ₀ x + σ * ψ ((x - c) / ((k : ℝ) + 2)⁻¹) = 0) :
    let η := fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹
    let Mk := fun k s ↦ ∫ x : ℝ, ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η k))
    let errk := fun k s ↦ kernelDerivErr f ρ z ψ σ (η k) s
    let G₀ := fun s ↦ ∫ x : ℝ, f (ρ s x) * deriv ψ₀ x
    (∀ k, AEStronglyMeasurable (Mk k) (volume.restrict (Icc t₀ T)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t₀ T), |Mk k s| ≤ 2 * R₀ * (2 * B)) ∧
      AEStronglyMeasurable (errk k) (volume.restrict (Icc t₀ T)) ∧
      (∀ᵐ s ∂volume.restrict (Icc t₀ T),
        |errk k s| ≤ (Cf * ∫ y, |deriv ψ y|) + (B * ∫ y, |deriv ψ y|) * |deriv z s|) ∧
      (∀ {s}, s ∈ Icc t₀ T → (∀ᵐ x ∂volume, ρ s x ∈ Icc m M) →
        ∀ᵐ x ∂volume, ‖ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η k))‖ ≤
          (Icc (-R₀) R₀).indicator (fun _ ↦ 2 * B) x) ∧
      (∀ {s}, s ∈ Icc t₀ T → LocallyIntegrable (ρ s) volume → (∀ᵐ x ∂volume, ρ s x ∈ Icc m M) →
        Integrable (fun x ↦ ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η k))) volume)) ∧
    (∀ᵐ s ∂volume.restrict (Icc t₀ T), Tendsto (fun k ↦ errk k s) atTop
      (𝓝 (σ * ((f (essLeftTrace (ρ s) (z s)) - deriv z s * essLeftTrace (ρ s) (z s)) *
          (∫ y in Ioo (-1) 0, deriv ψ y) +
        (f (essRightTrace (ρ s) (z s)) - deriv z s * essRightTrace (ρ s) (z s)) *
          (∫ y in Ioo 0 1, deriv ψ y))))) ∧
    (∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo t₀ T →
      ∀ k, (∫ s in Icc t₀ T, deriv χ s * Mk k s) +
          ∫ s in Icc t₀ T, χ s * (G₀ s + errk k s) = 0 ∧
        IntegrableOn (fun s ↦ deriv χ s * Mk k s) (Icc t₀ T) volume ∧
        IntegrableOn (fun s ↦ χ s * errk k s) (Icc t₀ T) volume) := by
  intro η Mk errk G₀
  have hρ_lp := (isScalarWeakSol1D_iff.mp hρ).1; have hcz := hz.continuousOn ht₀T.le
  have hψ_bd : ∀ y, |ψ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hψ_rg y).1], (hψ_rg y).2⟩
  obtain ⟨_, Lψ, Ldψ, _, hdψ_bd, hLψ, hLdψ, hdψ_int⟩ := contDiff_compactDeriv_bounds hψ_cd hdψ_ts
  obtain ⟨hη_mem, hη_lim⟩ := eta_inv_seq_mem_Ioo
  have hs_Icc := ae_slice_Icc hρ_lp hρ_mem (b := T) ht₀
  have hmaj : ∀ k {s}, s ∈ Icc t₀ T → (∀ᵐ x ∂volume, ρ s x ∈ Icc m M) → ∀ᵐ x ∂volume,
      ‖ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η k))‖ ≤ (Icc (-R₀) R₀).indicator (fun _ ↦ 2 * B) x :=
    fun k {s} hs hmem ↦ hmem.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; by_cases hxS : x ∈ Icc (-R₀) R₀
      · rw [indicator_of_mem hxS, abs_mul]
        have h2 : |ψ₀ x + σ * ψ ((x - z s) / η k)| ≤ 2 := (abs_add_le _ _).trans (by
          rw [abs_mul]; nlinarith [hψ₀_bd x, hψ_bd ((x - z s) / η k),
            abs_nonneg (ψ ((x - z s) / η k))])
        exact (mul_le_mul (hpt_bd _ hx).1 h2 (abs_nonneg _) hB).trans_eq (by ring)
      · rw [hsupp k (z s) ((hz_bd s hs).trans (by linarith)) x (abs_gt_of_notMem_Icc hxS),
          mul_zero, abs_zero, indicator_of_notMem hxS]
  have hMk_int : ∀ k {s}, s ∈ Icc t₀ T → LocallyIntegrable (ρ s) volume →
      (∀ᵐ x ∂volume, ρ s x ∈ Icc m M) →
      Integrable (fun x ↦ ρ s x * (ψ₀ x + σ * ψ ((x - z s) / η k))) volume :=
    fun k {s} hs hloc hmem ↦ integrable_kernel_diff_slice (h := id) hloc hmem continuous_id
      (fun y hy ↦ (hpt_bd y hy).1) hB hψ₀_cd.continuous hψ_cd.continuous hψ₀_bd ⟨1, hψ_bd⟩
      (hsupp k _ ((hz_bd _ hs).trans (by linarith)))
  have hMk_sm : ∀ k, AEStronglyMeasurable (Mk k) (volume.restrict (Icc t₀ T)) := fun k ↦
    kernel_diff_slice_aestronglyMeasurable hρ_lp continuous_id hψ₀_cd.continuous hψ_cd.continuous
      hcz ht₀ σ (η k)
  have hMk_bd : ∀ k, ∀ᵐ s ∂volume.restrict (Icc t₀ T), |Mk k s| ≤ 2 * R₀ * (2 * B) := fun k ↦ by
    filter_upwards [hs_Icc, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
    have hR₀0 : 0 ≤ R₀ := by linarith [abs_nonneg (z s), hz_bd s hs]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (hMk_int k hs hloc hmem).norm ((integrableOn_const (C := 2 * B)
        isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc)
      (hmaj k hs hmem)).trans_eq ?_)
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hsm_k : ∀ k (h : ℝ → ℝ), Continuous h → AEStronglyMeasurable
      (fun s ↦ ∫ x : ℝ, h (ρ s x) * deriv ψ ((x - z s) / η k)) (volume.restrict (Icc t₀ T)) :=
    fun k _ hh ↦ (kernel_diff_slice_aestronglyMeasurable hρ_lp hh continuous_zero
      (contDiff_continuous_deriv hψ_cd) hcz ht₀ 1 (η k)).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have herr_sm : ∀ k, AEStronglyMeasurable (errk k) (volume.restrict (Icc t₀ T)) := fun k ↦
    ((hsm_k k f hf).const_mul (σ * (η k)⁻¹)).sub
      ((hdz_int.aestronglyMeasurable.const_mul (σ * (η k)⁻¹)).mul (hsm_k k id continuous_id))
  have herr_bd : ∀ k, ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      |errk k s| ≤ (Cf * ∫ y, |deriv ψ y|) + (B * ∫ y, |deriv ψ y|) * |deriv z s| := fun k ↦ by
    filter_upwards [hs_Icc] with s ⟨_, hmem⟩
    have h1 := abs_inv_mul_kernel_integral_le hmem (fun y hy ↦ (hpt_bd y hy).2) hCf hdψ_int
      (hη_mem k).1 (x₀ := z s)
    have h2 := abs_inv_mul_kernel_integral_le hmem (fun y hy ↦ (hpt_bd y hy).1) hB hdψ_int
      (hη_mem k).1 (x₀ := z s) (h := id)
    dsimp [errk, kernelDerivErr]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [mul_assoc, abs_mul]
      exact (mul_le_mul hσ h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [show σ * (η k)⁻¹ * deriv z s * ∫ x, ρ s x * deriv ψ ((x - z s) / η k) =
          σ * deriv z s * ((η k)⁻¹ * ∫ x, ρ s x * deriv ψ ((x - z s) / η k)) by ring,
        abs_mul, abs_mul]
      calc |σ| * |deriv z s| * |(η k)⁻¹ * ∫ x, ρ s x * deriv ψ ((x - z s) / η k)|
          ≤ 1 * |deriv z s| * (B * ∫ y, |deriv ψ y|) := mul_le_mul (mul_le_mul_of_nonneg_right hσ
            (abs_nonneg _)) h2 (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
        _ = (B * ∫ y, |deriv ψ y|) * |deriv z s| := by ring
  refine ⟨fun k ↦ ⟨hMk_sm k, hMk_bd k, herr_sm k, herr_bd k, hmaj k, hMk_int k⟩, ?_,
    fun χ hχ_cd hχ_cs hχ_ts k ↦ ?_⟩
  · have htv_Icc : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_of_ae_restrict_of_subset
        (fun _ (hs : _ ∈ Ioo t₀ T) ↦ mem_Ioi.mpr (ht₀.trans hs.1)) htv_ae
    filter_upwards [hs_Icc, htv_Icc] with s ⟨hloc, hmem⟩ htv
    have hf_l := (tendsto_kernelDeriv_jump hloc htv hmem hf (contDiff_continuous_deriv hψ_cd)
      hdψ_ts (x₀ := z s)).comp hη_lim
    have hρ_l := (tendsto_kernelDeriv_jump hloc htv hmem continuous_id
      (contDiff_continuous_deriv hψ_cd) hdψ_ts (x₀ := z s)).comp hη_lim
    rw [show σ * ((f (essLeftTrace (ρ s) (z s)) - deriv z s * essLeftTrace (ρ s) (z s)) *
          (∫ y in Ioo (-1) 0, deriv ψ y) + (f (essRightTrace (ρ s) (z s)) - deriv z s *
          essRightTrace (ρ s) (z s)) * (∫ y in Ioo 0 1, deriv ψ y)) =
        σ * ((f (essLeftTrace (ρ s) (z s)) * (∫ y in Ioo (-1) 0, deriv ψ y) +
          f (essRightTrace (ρ s) (z s)) * (∫ y in Ioo 0 1, deriv ψ y)) - deriv z s *
          (id (essLeftTrace (ρ s) (z s)) * (∫ y in Ioo (-1) 0, deriv ψ y) +
            id (essRightTrace (ρ s) (z s)) * (∫ y in Ioo 0 1, deriv ψ y))) by
        simp only [id_eq]; ring]
    exact ((hf_l.sub (hρ_l.const_mul (deriv z s))).const_mul σ).congr'
      (Eventually.of_forall fun k ↦ by
        simp only [errk, η, kernelDerivErr, Function.comp_def, id_eq]; ring)
  · obtain ⟨Cχ0, Cdχ0, hCχ0, hCdχ0, hCχ_bd, hCdχ_bd⟩ := contDiff_compact_bounds hχ_cd hχ_cs
    have hdψ₀_int := integrableOn_flux_deriv_cutoff hf hρ_lp hρ_mem hCf
      (fun y hy ↦ (hpt_bd y hy).2) ht₀ (b := T) hχ_cd hψ₀_cd hsupp_dψ₀
    have hlim := weakSol_kernel_diff_limit hf hρ hρ_mem ht₀ ht₀T hχ_cd hχ_cs hχ_ts hψ₀_cd hψ_cd
      hψ₀_bd hψ_bd hdψ_bd hLψ hLdψ hψ_lo hψ_hi hdψ_ts hz hz_bd hR₀ (hsupp k) hsupp_dψ₀
      (hη_mem k) hσ hdψ₀_int
    refine ⟨by simpa only [Mk, G₀, errk, kernelDerivErr, add_sub_assoc] using hlim,
      Integrable.mono' (integrableOn_const (C := Cdχ0 * (2 * R₀ * (2 * B)))
          isCompact_Icc.measure_lt_top.ne)
        (((contDiff_continuous_deriv hχ_cd).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self).mul (hMk_sm k))
        ((hMk_bd k).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hCdχ_bd s) hs (abs_nonneg _) hCdχ0),
      Integrable.mono' (((integrableOn_const (C := Cf * ∫ y, |deriv ψ y|)
          isCompact_Icc.measure_lt_top.ne).add (hdz_int.abs.const_mul (B * ∫ y, |deriv ψ y|))
          ).const_mul Cχ0)
        ((hχ_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          (herr_sm k))
        ((herr_bd k).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hCχ_bd s) hs (abs_nonneg _) hCχ0)⟩

/-- **Transversal Rankine–Hugoniot trace identity along an absolutely continuous trajectory**:
for any weak solution `ρ` valued a.e. in `[m, M]` whose slices `ρ s` have finite total variation
a.e. on `[t₀, T]`, at almost every time `s ∈ (t₀, T)` the jump identity
`f(ρ_l(s)) - f(ρ_r(s)) = z'(s) * (ρ_l(s) - ρ_r(s))` holds between the left and right essential
traces along `(s, z s)`. -/
theorem rankineHugoniot_trace_ae_along_trajectory {f : ℝ → ℝ} (hf : Continuous f)
    {ρ : ℝ → ℝ → ℝ} (hρ : IsScalarWeakSol1D f ρ) {m M : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M)
    (htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T) {z : ℝ → ℝ}
    (hz : ODE.IsAbsolutelyContinuousOn z t₀ T) :
    ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
      f (essLeftTrace (ρ s) (z s)) - f (essRightTrace (ρ s) (z s)) =
        deriv z s * (essLeftTrace (ρ s) (z s) - essRightTrace (ρ s) (z s)) := by
  obtain ⟨ψL, ψR, hψL_cd, hψR_cd, hψL_rg, hψR_rg, hψL_lo, hψL_hi0, hψR_lo0, hψR_hi,
    hdψL_ts, hdψR_ts, _, _, hL_int1, hL_int0, hR_int0, hR_int1⟩ := exists_left_right_antideriv_bumps
  have hψL_hi : ∀ y ≥ 1, ψL y = 1 := fun y hy ↦ hψL_hi0 y (by linarith)
  have hψR_lo : ∀ y ≤ -1, ψR y = 0 := fun y hy ↦ hψR_lo0 y (by linarith)
  have hψL_bd : ∀ y, |ψL y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hψL_rg y).1], (hψL_rg y).2⟩
  have hψR_bd : ∀ y, |ψR y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hψR_rg y).1], (hψR_rg y).2⟩
  have hdψL_ts1 : tsupport (deriv ψL) ⊆ Ioo (-1) 1 :=
    hdψL_ts.trans fun _ hy ↦ ⟨hy.1, hy.2.trans zero_lt_one⟩
  have hdψR_ts1 : tsupport (deriv ψR) ⊆ Ioo (-1) 1 :=
    hdψR_ts.trans fun _ hy ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans hy.1, hy.2⟩
  obtain ⟨Rz, hRz_mem⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.continuousOn ht₀T.le)
  let Rz0 : ℝ := max Rz 0; have hRz0 : 0 ≤ Rz0 := le_max_right _ _
  have hz_bd : ∀ s ∈ Icc t₀ T, |z s| ≤ Rz0 := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hRz_mem s hs).trans (le_max_left _ _)
  obtain ⟨ψ₀, hψ₀_cd, hψ₀_nn, hψ₀_le, hψ₀_lo, hψ₀_hi, hdψ₀_ts, _, _⟩ := exists_antideriv_bump
  let ψCut : ℝ → ℝ := fun x ↦ -ψ₀ (x - (Rz0 + 3))
  have hψCut_cd : ContDiff ℝ ∞ ψCut := (hψ₀_cd.comp (contDiff_id.sub contDiff_const)).neg
  have hψCut_bd : ∀ x, |ψCut x| ≤ 1 := fun x ↦ by
    dsimp [ψCut]; rw [abs_neg, abs_of_nonneg (hψ₀_nn _)]; exact hψ₀_le _
  let R₀ : ℝ := Rz0 + 5; have hR₀_ge : Rz0 + 2 ≤ R₀ := by dsimp [R₀]; linarith
  have hsupp_dψCut : ∀ x, R₀ < |x| → deriv ψCut x = 0 := fun x hx ↦ by
    have h1 : deriv ψCut x = -deriv ψ₀ (x - (Rz0 + 3)) := by
      simpa [ψCut, Function.comp_def] using
        ((contDiff_hasDerivAt hψ₀_cd _).comp x ((hasDerivAt_id x).sub_const (Rz0 + 3))).neg.deriv
    rw [h1, neg_eq_zero]; refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx; linarith [(hdψ₀_ts hm).1]
    · rw [abs_of_nonneg hp] at hx; linarith [(hdψ₀_ts hm).2]
  have hvanish : ∀ {ψ : ℝ → ℝ}, (∀ y ≤ -1, ψ y = 0) → (∀ y ≥ 1, ψ y = 1) →
      ∀ k : ℕ, ∀ c, |c| ≤ Rz0 + 1 → ∀ x, R₀ < |x| →
      ψCut x + 1 * ψ ((x - c) / ((k : ℝ) + 2)⁻¹) = 0 := fun hlo hhi k c hc x hx ↦ by
    have hk := eta_inv_seq_mem_Ioo.1 k; have hc' := abs_le.mp hc
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx
      rw [show ψCut x = 0 by dsimp [ψCut]; rw [hψ₀_lo _ (by linarith), neg_zero],
        hlo _ ((div_le_iff₀ hk.1).mpr (by nlinarith [hk.2]))]; ring
    · rw [abs_of_nonneg hp] at hx
      rw [show ψCut x = -1 by dsimp [ψCut]; rw [hψ₀_hi _ (by linarith)],
        hhi _ ((le_div_iff₀ hk.1).mpr (by nlinarith [hk.2]))]; ring
  obtain ⟨B, Cf, hB, hCf, hpt_bd, _⟩ := ae_bounds_of_mem_Icc hf hρ_mem
  have hρ_lp := (isScalarWeakSol1D_iff.mp hρ).1
  have hs_slice_Icc := ae_slice_Icc hρ_lp hρ_mem (b := T) ht₀
  have hdz_int := ac_deriv_integrableOn ht₀T.le hz
  obtain ⟨hLp, hL_lim, hL_weak⟩ := weakSol_kernel_bump_step hf hρ hρ_mem hB hCf hpt_bd htv_ae ht₀
    ht₀T hz hdz_int hz_bd hR₀_ge hψCut_cd hψCut_bd hsupp_dψCut hψL_cd hψL_rg hψL_lo hψL_hi
    hdψL_ts1 (σ := 1) (by norm_num) (hvanish hψL_lo hψL_hi)
  obtain ⟨hRp, hR_lim, hR_weak⟩ := weakSol_kernel_bump_step hf hρ hρ_mem hB hCf hpt_bd htv_ae ht₀
    ht₀T hz hdz_int hz_bd hR₀_ge hψCut_cd hψCut_bd hsupp_dψCut hψR_cd hψR_rg hψR_lo hψR_hi
    hdψR_ts1 (σ := 1) (by norm_num) (hvanish hψR_lo hψR_hi)
  let η : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let g : ℝ → ℝ := fun s ↦
    (f (essLeftTrace (ρ s) (z s)) - deriv z s * essLeftTrace (ρ s) (z s)) -
      (f (essRightTrace (ρ s) (z s)) - deriv z s * essRightTrace (ρ s) (z s))
  let gL : ℕ → ℝ → ℝ := fun k s ↦ kernelDerivErr f ρ z ψL 1 (η k) s
  let gR : ℕ → ℝ → ℝ := fun k s ↦ kernelDerivErr f ρ z ψR 1 (η k) s
  have hG_sm : ∀ k, AEStronglyMeasurable (fun s ↦ gL k s - gR k s) (volume.restrict (Icc t₀ T)) :=
    fun k ↦ (hLp k).2.2.1.sub (hRp k).2.2.1
  have hG_lim_Icc : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      Tendsto (fun k ↦ gL k s - gR k s) atTop (𝓝 (g s)) := by
    filter_upwards [hL_lim, hR_lim] with s hL hR
    rw [hL_int1, hL_int0, mul_one, mul_zero, add_zero, one_mul] at hL
    rw [hR_int0, hR_int1, mul_zero, mul_one, zero_add, one_mul] at hR; exact hL.sub hR
  have hint_zero : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo t₀ T →
      ∫ s in Ioo t₀ T, χ s * g s = 0 := fun χ hχ_cd hχ_cs hχ_ts ↦ by
    obtain ⟨Cχ0, Cdχ0, hCχ0, hCdχ0, hCχ_bd, hCdχ_bd⟩ := contDiff_compact_bounds hχ_cd hχ_cs
    have hdψCut_int := integrableOn_flux_deriv_cutoff hf hρ_lp hρ_mem hCf
      (fun y hy ↦ (hpt_bd y hy).2) ht₀ (b := T) hχ_cd hψCut_cd hsupp_dψCut
    let ML : ℕ → ℝ → ℝ := fun k s ↦ ∫ x : ℝ, ρ s x * (ψCut x + 1 * ψL ((x - z s) / η k))
    let MR : ℕ → ℝ → ℝ := fun k s ↦ ∫ x : ℝ, ρ s x * (ψCut x + 1 * ψR ((x - z s) / η k))
    have hdiff_eq : ∀ k, (∫ s in Icc t₀ T, deriv χ s * (ML k s - MR k s)) +
        (∫ s in Icc t₀ T, χ s * (gL k s - gR k s)) = 0 := fun k ↦ by
      obtain ⟨h1, hML_i, hχL_i⟩ := hL_weak χ hχ_cd hχ_cs hχ_ts k
      obtain ⟨h2, hMR_i, hχR_i⟩ := hR_weak χ hχ_cd hχ_cs hχ_ts k
      have hsp : ∀ {gk : ℝ → ℝ}, IntegrableOn (fun s ↦ χ s * gk s) (Icc t₀ T) volume →
          ∫ s in Icc t₀ T, χ s * ((∫ x : ℝ, f (ρ s x) * deriv ψCut x) + gk s) =
            (∫ s in Icc t₀ T, χ s * ∫ x : ℝ, f (ρ s x) * deriv ψCut x) +
              ∫ s in Icc t₀ T, χ s * gk s := fun {gk} hgk ↦ by
        rw [← integral_add hdψCut_int hgk]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_add _ _ _
      dsimp only at h1 h2; rw [hsp hχL_i] at h1; rw [hsp hχR_i] at h2
      have hm_sub : ∫ s in Icc t₀ T, deriv χ s * (ML k s - MR k s) =
          (∫ s in Icc t₀ T, deriv χ s * ML k s) - ∫ s in Icc t₀ T, deriv χ s * MR k s := by
        rw [← integral_sub hML_i hMR_i]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_sub _ _ _
      have hg_sub : ∫ s in Icc t₀ T, χ s * (gL k s - gR k s) =
          (∫ s in Icc t₀ T, χ s * gL k s) - ∫ s in Icc t₀ T, χ s * gR k s := by
        rw [← integral_sub hχL_i hχR_i]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_sub _ _ _
      rw [hm_sub, hg_sub]; linarith
    have hM_lim : Tendsto (fun k ↦ ∫ s in Icc t₀ T, deriv χ s * (ML k s - MR k s)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [mul_zero, zero_mul] using
        (((eta_inv_seq_mem_Ioo.2.mono_right nhdsWithin_le_nhds).const_mul
          (Cdχ0 * (4 * B))).mul_const (T - t₀)))
      have hsub_int : IntegrableOn (fun s ↦ deriv χ s * (ML k s - MR k s)) (Icc t₀ T) volume :=
        (((hL_weak χ hχ_cd hχ_cs hχ_ts k).2.1).sub
          ((hR_weak χ hχ_cd hχ_cs hχ_ts k).2.1)).congr_fun_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hsub_int.norm
        (integrableOn_const (C := Cdχ0 * (4 * B) * η k) isCompact_Icc.measure_lt_top.ne) ?_
        ).trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht₀T.le)]; ring))
      filter_upwards [hs_slice_Icc, ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
      have hkpos : 0 < η k := (eta_inv_seq_mem_Ioo.1 k).1
      have hiL := (hLp k).2.2.2.2.2 hs hloc hmem; have hiR := (hRp k).2.2.2.2.2 hs hloc hmem
      have hM_sub : ML k s - MR k s =
          ∫ x : ℝ, ρ s x * (ψL ((x - z s) / η k) - ψR ((x - z s) / η k)) := by
        rw [← integral_sub hiL hiR]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      have hM_bd : |ML k s - MR k s| ≤ 4 * B * η k := by
        rw [hM_sub, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
        have hmaj : ∀ᵐ x ∂volume, ‖ρ s x * (ψL ((x - z s) / η k) - ψR ((x - z s) / η k))‖ ≤
            (Icc (z s - η k) (z s + η k)).indicator (fun _ ↦ 2 * B) x := hmem.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; by_cases hxJ : x ∈ Icc (z s - η k) (z s + η k)
          · rw [indicator_of_mem hxJ, abs_mul]
            exact (mul_le_mul (hpt_bd _ hx).1 ((abs_sub _ _).trans (by
              linarith [hψL_bd ((x - z s) / η k), hψR_bd ((x - z s) / η k)]))
              (abs_nonneg _) hB).trans_eq (mul_comm B 2)
          · rw [indicator_of_notMem hxJ]; rw [mem_Icc, not_and_or, not_le, not_le] at hxJ
            rcases hxJ with hlt | hgt
            · simp [hψL_lo ((x - z s) / η k) ((div_le_iff₀ hkpos).mpr (by linarith)),
                hψR_lo ((x - z s) / η k) ((div_le_iff₀ hkpos).mpr (by linarith))]
            · simp [hψL_hi ((x - z s) / η k) ((le_div_iff₀ hkpos).mpr (by linarith)),
                hψR_hi ((x - z s) / η k) ((le_div_iff₀ hkpos).mpr (by linarith))]
        refine (integral_mono_ae ((hiL.sub hiR).congr (ae_of_all _ fun _ ↦ by dsimp; ring)).norm
          ((integrableOn_const (C := 2 * B) isCompact_Icc.measure_lt_top.ne).integrable_indicator
            measurableSet_Icc) hmaj).trans_eq ?_
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hCdχ_bd s) hM_bd (abs_nonneg _) hCdχ0).trans_eq (by ring)
    let cL := Cf * ∫ y, |deriv ψL y|; let bL := B * ∫ y, |deriv ψL y|
    let cR := Cf * ∫ y, |deriv ψR y|; let bR := B * ∫ y, |deriv ψR y|
    have hdomG : IntegrableOn (fun s ↦ Cχ0 * ((cL + bL * |deriv z s|) + (cR + bR * |deriv z s|)))
        (Icc t₀ T) volume := (((integrableOn_const (C := cL) isCompact_Icc.measure_lt_top.ne).add
      (hdz_int.abs.const_mul bL)).add ((integrableOn_const (C := cR)
      isCompact_Icc.measure_lt_top.ne).add (hdz_int.abs.const_mul bR))).const_mul Cχ0
    have hg_Icc := tendsto_integral_of_dominated_convergence _ (fun k ↦
      (hχ_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul (hG_sm k))
      hdomG (fun k ↦ by
        filter_upwards [(hLp k).2.2.2.1, (hRp k).2.2.2.1] with s h1 h2
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCχ_bd s) ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _) hCχ0)
      (hG_lim_Icc.mono fun _ hs ↦ tendsto_const_nhds.mul hs)
    have h0 := tendsto_nhds_unique ((hM_lim.add hg_Icc).congr'
      (Eventually.of_forall fun k ↦ hdiff_eq k)) tendsto_const_nhds
    rwa [zero_add, setIntegral_congr_set Ioo_ae_eq_Icc.symm] at h0
  have hg_int_Ioo : IntegrableOn g (Ioo t₀ T) volume := by
    refine Integrable.mono' ((integrableOn_const (C := 2 * Cf) measure_Ioo_lt_top.ne).add
        ((hdz_int.mono_set Ioo_subset_Icc_self).abs.const_mul (2 * B)))
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ (hG_sm k).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hG_lim_Icc)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hs_slice_Icc,
      ae_restrict_of_ae_restrict_of_subset
        (fun (s : ℝ) (hs : s ∈ Ioo t₀ T) ↦ mem_Ioi.mpr (ht₀.trans hs.1)) htv_ae]
      with s ⟨hloc, hmem⟩ htv
    have htr := (exists_tendsto_essTraces_of_totalVariationOn_lt_top hloc htv (z s)).2.2 m M hmem
    rw [Real.norm_eq_abs]; dsimp [g]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_left (hpt_bd _ htr.2).1 (abs_nonneg (deriv z s)),
      mul_le_mul_of_nonneg_left (hpt_bd _ htr.1).1 (abs_nonneg (deriv z s)),
      (hpt_bd _ htr.2).2, (hpt_bd _ htr.1).2]
  have hzero_ae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hg_int_Ioo.locallyIntegrableOn fun χ hχ_cd hχ_cs hχ_ts ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo t₀ T) fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hχ_ts hm)]]
      simpa only [smul_eq_mul] using hint_zero χ hχ_cd hχ_cs hχ_ts
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hzero_ae] with s hs
  dsimp [g] at hs; linarith

/-- **No shock-tracking for Filippov trajectories in traffic flow**: for strictly decreasing
continuous speed `w` on `[0, 1]` and positive densities `ρ ∈ [m_ρ, 1]` with `m_ρ > 0` of a.e.
finite spatial total variation, any Filippov trajectory `z` avoids shocks a.e. on `(t₀, T)`:
`essLeftTrace (ρ s) (z s) = essRightTrace (ρ s) (z s)` and
`deriv z s = w (essRightTrace (ρ s) (z s))` a.e. on `Ioo t₀ T`. -/
theorem ae_essTraces_eq_along_filippovTrajectory {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_anti : StrictAntiOn w (Icc 0 1)) {ρ : ℝ → ℝ → ℝ}
    (hρ : IsScalarWeakSol1D (trafficFlux w) ρ) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m_ρ 1)
    (htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T) {z : ℝ → ℝ}
    (hz : IsFilippovTrajectoryOn w ρ t₀ T x₀ z) :
    ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
      essLeftTrace (ρ s) (z s) = essRightTrace (ρ s) (z s) ∧
        essRightTrace (ρ s) (z s) ∈ Icc m_ρ 1 ∧ deriv z s = w (essRightTrace (ρ s) (z s)) := by
  have hf_cont : Continuous (trafficFlux w) := by
    rw [trafficFlux_def]; exact continuous_id.mul hw_cont
  obtain ⟨v, hv_int, hv_rep, hv_mem⟩ :=
    ODE.isNonautDiffInclusionSolOn_iff.mp (isFilippovTrajectoryOn_iff.mp hz).2
  have hdz_eq : ∀ᵐ s ∂volume.restrict (Icc t₀ T), deriv z s = v s :=
    (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T.le hv_int hv_rep).mono fun _ h ↦ h.deriv
  have hsub_Ioi : Ioo t₀ T ⊆ Ioi 0 := fun _ hs ↦ mem_Ioi.mpr (ht₀.trans hs.1)
  filter_upwards [rankineHugoniot_trace_ae_along_trajectory hf_cont hρ hρ_mem htv_ae ht₀ ht₀T
      ⟨v, hv_int, hv_rep⟩, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hdz_eq,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv_mem,
    ae_restrict_of_ae_restrict_of_subset hsub_Ioi
      (ae_slice_locallyIntegrable_and_mem_Icc (isScalarWeakSol1D_iff.mp hρ).1 hρ_mem),
    ae_restrict_of_ae_restrict_of_subset hsub_Ioi htv_ae]
    with s hrh_s hdz_s hv_s ⟨hloc, hmem⟩ htv
  have htr := (exists_tendsto_essTraces_of_totalVariationOn_lt_top hloc htv (z s)).2.2 m_ρ 1 hmem
  have heq : essLeftTrace (ρ s) (z s) = essRightTrace (ρ s) (z s) := by
    by_contra hne
    have hspeed : deriv z s = rankineHugoniotSpeed (trafficFlux w)
        (essLeftTrace (ρ s) (z s)) (essRightTrace (ρ s) (z s)) := by
      rw [rankineHugoniotSpeed_apply, eq_div_iff (sub_ne_zero.mpr hne)]; linarith
    have hlt := traffic_rankineHugoniotSpeed_lt_min hw_anti
      ⟨hm_ρ.trans_le htr.2.1, htr.2.2⟩ ⟨hm_ρ.trans_le htr.1.1, htr.1.2⟩ hne
    have hfil : deriv z s ∈ filippovVelSet w ρ s (z s) := hdz_s ▸ hv_s
    rw [filippovVelSet_apply, ODE.mem_filippovInterval_iff] at hfil
    rw [← hspeed, min_comm] at hlt; linarith [hfil.1, hlt]
  have hfil : deriv z s ∈ filippovVelSet w ρ s (z s) := hdz_s ▸ hv_s
  rw [filippovVelSet_apply, heq, ODE.filippovInterval_self, mem_singleton_iff] at hfil
  exact ⟨heq, htr.1, hfil⟩

private lemma continuous_comp_clampUnit {w : ℝ → ℝ} {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc 0 1)) : Continuous (w ∘ clampUnit) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦
    (hw_lip.dist_le_mul _ (clampUnit_mem_Icc x) _ (clampUnit_mem_Icc y)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using
        lipschitzWith_clampUnit.dist_le_mul x y) Lw.coe_nonneg)).continuous

/-- Clamped traffic-speed variant of `ae_essTraces_eq_along_filippovTrajectory`, requiring
`StrictAntiOn w (Icc 0 1)` and `LipschitzOnWith Lw w (Icc 0 1)` without assuming global continuity
of `w` outside `[0, 1]`. -/
theorem ae_essTraces_eq_along_filippovTrajectory_clamp {w : ℝ → ℝ} {Lw : ℝ≥0}
    (hw_anti : StrictAntiOn w (Icc 0 1)) (hw_lip : LipschitzOnWith Lw w (Icc 0 1))
    {ρ : ℝ → ℝ → ℝ} (hρ : IsScalarWeakSol1D (trafficFlux (w ∘ clampUnit)) ρ)
    {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m_ρ 1)
    (htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T) {z : ℝ → ℝ}
    (hz : IsFilippovTrajectoryOn (w ∘ clampUnit) ρ t₀ T x₀ z) :
    ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
      essLeftTrace (ρ s) (z s) = essRightTrace (ρ s) (z s) ∧
        essRightTrace (ρ s) (z s) ∈ Icc m_ρ 1 ∧ deriv z s = w (essRightTrace (ρ s) (z s)) := by
  have hw_anti_c : StrictAntiOn (w ∘ clampUnit) (Icc 0 1) := fun x hx y hy hxy ↦ by
    simp only [Function.comp_apply, clampUnit_eq_self hx, clampUnit_eq_self hy]
    exact hw_anti hx hy hxy
  refine (ae_essTraces_eq_along_filippovTrajectory (continuous_comp_clampUnit hw_lip) hw_anti_c
    hρ hm_ρ hρ_mem htv_ae ht₀ ht₀T hz).mono fun s ⟨heq, hmem, hderiv⟩ ↦ ⟨heq, hmem, ?_⟩
  rwa [Function.comp_apply, clampUnit_eq_self ⟨hm_ρ.le.trans hmem.1, hmem.2⟩] at hderiv

end TransversalTraces

/-! ### Section 2: Uniform Ramp Family, Du Bois–Reymond, and Lagrangian Mass Conservation -/

section MassConservation

private lemma kruzkov1D_tendsto_l1_Icc_loc {f : ℝ → ℝ} {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v) {a b t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝[≥] t) (𝓝 0) ∧
      (0 < t → Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝 t) (𝓝 0)) := by
  have hc0 : Tendsto (fun s ↦ (eLpNorm (fun x ↦ v s x - v t x) 1
      (volume.restrict (Icc a b))).toReal) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv.tendsto_l1 isCompact_Icc ht)
  have hc : Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝[Ici 0] t) (𝓝 0) :=
    hc0.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
      have hi : IntegrableOn (fun x ↦ v s x - v t x) (Icc a b) volume :=
        ((hv.locallyIntegrable hs).sub (hv.locallyIntegrable ht)).integrableOn_isCompact
          isCompact_Icc
      dsimp only; rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; simp [Real.norm_eq_abs])
  refine ⟨hc.mono_left (nhdsWithin_mono t (Ici_subset_Ici.mpr ht)), fun ht_pos ↦ ?_⟩
  rwa [nhdsWithin_eq_nhds.mpr
    (mem_of_superset (isOpen_Ioi.mem_nhds ht_pos) Ioi_subset_Ici_self)] at hc

/-- Space-time `(0, ∞) × ℝ` invariant-interval bound `ρ p.1 p.2 ∈ Icc m M` for a 1D Kružkov
entropy solution with locally Lipschitz flux. -/
theorem ae_mem_Icc_prod_of_kruzkov {f : ℝ → ℝ} (hf : LocallyLipschitz f) {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (hρ : TauCeti.PDE.IsKruzkovEntropySolution1D f ρ₀ ρ) {m M : ℝ} (hmM : m ≤ M)
    (hρ₀ : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m M) :
    ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m M := by
  let g := hρ.memLp_top.aestronglyMeasurable.mk (uncurry ρ)
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) =
      (volume.restrict (Ioi 0)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have h1 : uncurry ρ =ᵐ[(volume.restrict (Ioi 0)).prod volume] g :=
    hprod ▸ hρ.memLp_top.aestronglyMeasurable.ae_eq_mk
  have hS_null : ((volume.restrict (Ioi 0)).prod volume) (g ⁻¹' Icc m M)ᶜ = 0 := by
    rw [Measure.measure_prod_null (measurableSet_Icc.preimage
      hρ.memLp_top.aestronglyMeasurable.stronglyMeasurable_mk.measurable).compl]
    filter_upwards [Measure.ae_ae_of_ae_prod h1, ae_restrict_mem measurableSet_Ioi] with s hseq hs
    rw [Pi.zero_apply,
      show Prod.mk s ⁻¹' (g ⁻¹' Icc m M)ᶜ = {x | ¬ (g (s, x) ∈ Icc m M)} from rfl, ← ae_iff]
    exact (hseq.and (kruzkov1D_ae_mem_Icc_locLip hf hρ hmM hρ₀ (mem_Ioi.mp hs).le)).mono
      fun _ ⟨hx1, hx2⟩ ↦ hx1 ▸ hx2
  rw [hprod]; filter_upwards [h1, ae_iff.mpr hS_null] with p hp1 hp2
  change g p ∈ Icc m M at hp2; rwa [show ρ p.1 p.2 = g p from hp1]

/-- Existence of a translation-invariant family of smooth monotone ramps `ψA` transitioning on
`(A - 1, A)` with uniform derivative bound `Cd` and unit derivative integral. -/
theorem exists_uniform_shifted_ramps :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ A : ℝ, ∃ ψA : ℝ → ℝ, ContDiff ℝ ∞ ψA ∧
      (∀ x, 0 ≤ ψA x ∧ ψA x ≤ 1) ∧ (∀ x ≤ A - 1, ψA x = 0) ∧ (∀ x ≥ A, ψA x = 1) ∧
      tsupport (deriv ψA) ⊆ Ioo (A - 1) A ∧ (∀ x, |deriv ψA x| ≤ Cd) ∧
      ∫ x : ℝ, deriv ψA x = 1 := by
  obtain ⟨ψ₀, _, hψ₀_cd, _, hψ₀_rg, _, hψ₀_lo, hψ₀_hi, _, _, hdψ₀_ts, _, _, _,
    h_int1, _, _, _⟩ := exists_left_right_antideriv_bumps
  obtain ⟨Cd, _, _, hCd0, hdψ₀_bd, _, _, _⟩ := contDiff_compactDeriv_bounds hψ₀_cd
    (hdψ₀_ts.trans fun y hy ↦ ⟨hy.1, hy.2.trans zero_lt_one⟩)
  refine ⟨Cd, hCd0, fun A ↦ ?_⟩
  let ψA : ℝ → ℝ := fun x ↦ ψ₀ (x - A)
  have hd_eq : ∀ x, deriv ψA x = deriv ψ₀ (x - A) := fun x ↦ by
    simpa [ψA, Function.comp_def] using
      ((contDiff_hasDerivAt hψ₀_cd (x - A)).comp x ((hasDerivAt_id x).sub_const A)).deriv
  have hpre : (fun y ↦ ψ₀ (1 * y + (-A))) = ψA := by ext y; simp [ψA, sub_eq_add_neg]
  refine ⟨ψA, hψ₀_cd.comp (contDiff_id.sub contDiff_const), fun _ ↦ hψ₀_rg _,
    fun _ hx ↦ hψ₀_lo _ (by linarith), fun _ hx ↦ hψ₀_hi _ (by linarith),
    hpre ▸ tsupport_deriv_affine_subset hψ₀_cd (p := 1) (q := -A) (c := A - 1) (d := A)
      one_ne_zero hdψ₀_ts fun _ ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun x ↦ (hd_eq x).symm ▸ hdψ₀_bd _, ?_⟩
  simp_rw [hd_eq]; rw [integral_sub_right_eq_self (f := deriv ψ₀) A,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1 : ℝ) 0) fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hdψ₀_ts hm), h_int1]

private lemma continuousOn_const_of_integral_deriv_eq_zero {t₀ T : ℝ} (ht₀T : t₀ < T) {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc t₀ T))
    (hH_int : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo t₀ T →
      ∫ s in Ioo t₀ T, deriv χ s * H s = 0) :
    ∀ t ∈ Icc t₀ T, H t = H t₀ := by
  obtain ⟨c, hc⟩ :=
    (hH_cont.mono Ioo_subset_Icc_self).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
      fun χ hχ_cd hχ_ts ↦ by
        have hχ_cs : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
          isCompact_Icc fun s hs ↦ Ioo_subset_Icc_self (hχ_ts (subset_tsupport _ hs))
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo t₀ T) fun s hs ↦ by
          have hev : χ =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hs (hχ_ts hm)
          simp [((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv]]
        simpa only [smul_eq_mul] using hH_int χ hχ_cd hχ_cs hχ_ts
  have hIcc : ∀ t ∈ Icc t₀ T, H t = c := fun t ht ↦
    have : (𝓝[Ioo t₀ T] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht₀T.ne]; exact ht)
    tendsto_nhds_unique ((hH_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hs ↦ (hc hs).symm))
  intro t ht; rw [hIcc t ht, hIcc t₀ ⟨le_rfl, ht₀T.le⟩]

private lemma integral_deriv_mul_primitive_eq_neg {t₀ T : ℝ} {G₀ : ℝ → ℝ}
    (hG₀_int : IntegrableOn G₀ (Icc t₀ T) volume) {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_ts : tsupport χ ⊆ Ioo t₀ T) :
    ∫ s in Ioo t₀ T, deriv χ s * (∫ u in t₀..s, (Icc t₀ T).indicator G₀ u) =
      -∫ u in Ioo t₀ T, χ u * G₀ u := by
  let F : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, (Icc t₀ T).indicator G₀ u
  have hF_eq : ∀ s ∈ Icc t₀ T, F s = ∫ u in t₀..s, G₀ u := fun s hs ↦
    intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
      rw [uIoc_of_le hs.1] at hu
      exact indicator_of_mem (s := Icc t₀ T) ⟨hu.1.le, hu.2.trans hs.2⟩ G₀)
  have hdχ_c := contDiff_continuous_deriv hχ_cd
  let μI := volume.restrict (Ioo t₀ T); let S_le : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hp_int : Integrable (fun p : ℝ × ℝ ↦ S_le.indicator (fun q ↦ deriv χ q.1 * G₀ q.2) p)
      (μI.prod μI) :=
    (((hdχ_c.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self).mul_prod (hG₀_int.mono_set Ioo_subset_Icc_self)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hLHS : ∫ s in Ioo t₀ T, deriv χ s * F s =
      ∫ p : ℝ × ℝ, S_le.indicator (fun q ↦ deriv χ q.1 * G₀ q.2) p ∂(μI.prod μI) := by
    rw [integral_prod _ hp_int]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hF_Ioo : F s = ∫ u in Ioo t₀ T, if u ≤ s then G₀ u else 0 := by
      rw [hF_eq s (Ioo_subset_Icc_self hs), intervalIntegral.integral_of_le hs.1.le,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ∈ Ioo t₀ T <;> by_cases hle : u ≤ s
      · simp [hu, hle, hu.1]
      · simp [hu, hle]
      all_goals simp [hu, show u ∉ Ioc t₀ s from fun h ↦ hu ⟨h.1, h.2.trans_lt hs.2⟩]
    rw [hF_Ioo, ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [indicator_apply]; simp only [S_le, mem_ofPred_eq]; split_ifs <;> simp
  rw [hLHS, integral_prod_symm _ hp_int, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have h_in : (∫ s in Ioo t₀ T, S_le.indicator (fun q ↦ deriv χ q.1 * G₀ q.2) (s, u)) =
      (∫ s in u..T, deriv χ s) * G₀ u := by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (g := (Ico u T).indicator fun s ↦ deriv χ s * G₀ u) (fun s hs ↦ by
          rw [indicator_apply, indicator_apply]
          simp only [S_le, mem_ofPred_eq, mem_Ico]; by_cases h2 : u ≤ s <;> simp [h2, hs.2]),
      setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (show Ico u T ⊆ Ioo t₀ T from fun _ h ↦ ⟨hu.1.trans_le h.1, h.2⟩),
      setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_mul_const]
  rw [h_in, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ contDiff_hasDerivAt hχ_cd s) (hdχ_c.intervalIntegrable u T),
    image_eq_zero_of_notMem_tsupport fun hm ↦ (hχ_ts hm).2.ne rfl]; ring

/-- **Lagrangian mass conservation along a Filippov trajectory**: for a continuous strictly
decreasing traffic velocity `w` on `[0, 1]`, a Kružkov entropy solution `ρ` valued a.e. in
`[m_ρ, 1]` (`m_ρ > 0`) with a.e. finite spatial TV, any Filippov trajectory `z` on `[t₀, T]`
bounded below by `A`, and any smooth ramp `ψA` from `0` (`x ≤ A - 1`) to `1` (`x ≥ A`), the
weighted mass `(∫ x in Icc (A - 1) A, ρ t x * ψA x) + ∫ x in Icc A (z t), ρ t x` evolves via
the time integral of `∫ x, trafficFlux w (ρ s x) * deriv ψA x`. -/
theorem lagrangian_mass_conservation_avg {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_anti : StrictAntiOn w (Icc 0 1)) {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w) ρ₀ ρ)
    {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m_ρ 1)
    (htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T) {z : ℝ → ℝ}
    (hz : IsFilippovTrajectoryOn w ρ t₀ T x₀ z) {A : ℝ} (hAz : ∀ s ∈ Icc t₀ T, A ≤ z s)
    {ψA : ℝ → ℝ} (hψA_cd : ContDiff ℝ ∞ ψA) (hψA_rg : ∀ x, 0 ≤ ψA x ∧ ψA x ≤ 1)
    (hψA_lo : ∀ x ≤ A - 1, ψA x = 0) (hψA_hi : ∀ x ≥ A, ψA x = 1)
    (hdψA_ts : tsupport (deriv ψA) ⊆ Ioo (A - 1) A) :
    ∀ t ∈ Icc t₀ T,
      (∫ x in Icc (A - 1) A, ρ t x * ψA x) + ∫ x in Icc A (z t), ρ t x =
        (∫ x in Icc (A - 1) A, ρ t₀ x * ψA x) + (∫ x in Icc A (z t₀), ρ t₀ x) +
          ∫ s in t₀..t, ∫ x : ℝ, trafficFlux w (ρ s x) * deriv ψA x := by
  let f : ℝ → ℝ := trafficFlux w
  have hf_cont : Continuous f := by dsimp [f]; rw [trafficFlux_def]; exact continuous_id.mul hw_cont
  have hρ : IsScalarWeakSol1D f ρ := IsKruzkovEntropySolution1D.isScalarWeakSol1D hf_cont hρ_sol
  have hρ_lp := (isScalarWeakSol1D_iff.mp hρ).1
  obtain ⟨_, ψR, _, hψR_cd, _, hψR_rg, _, _, hψR_lo0, hψR_hi, _, hdψR_ts, _, _,
    _, _, hR_int0, hR_int1⟩ := exists_left_right_antideriv_bumps
  have hψR_lo : ∀ y ≤ -1, ψR y = 0 := fun y hy ↦ hψR_lo0 y (by linarith)
  have hψA_bd : ∀ x, |ψA x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hψA_rg x).1], (hψA_rg x).2⟩
  have hdψR_ts1 : tsupport (deriv ψR) ⊆ Ioo (-1) 1 :=
    hdψR_ts.trans fun y hy ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans hy.1, hy.2⟩
  obtain ⟨vz, hvz_int, hvz_rep, _⟩ :=
    ODE.isNonautDiffInclusionSolOn_iff.mp (isFilippovTrajectoryOn_iff.mp hz).2
  have hz_ac : ODE.IsAbsolutelyContinuousOn z t₀ T :=
    ODE.isAbsolutelyContinuousOn_iff.mpr ⟨vz, hvz_int, hvz_rep⟩
  have hcz := hz_ac.continuousOn ht₀T.le
  obtain ⟨Rz, hRz_mem⟩ := isCompact_Icc.exists_bound_of_continuousOn hcz
  let Rz0 : ℝ := max Rz (max |A| 0); let R₀ : ℝ := Rz0 + 3
  have hz_bd : ∀ s ∈ Icc t₀ T, |z s| ≤ Rz0 := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hRz_mem s hs).trans (le_max_left _ _)
  have hA_bd : |A| ≤ Rz0 := (le_max_left _ _).trans (le_max_right _ _)
  have hsupp_dψA := deriv_eq_zero_of_tsupport_Ioo_abs (R := R₀) hdψA_ts
    (by linarith [(abs_le.mp hA_bd).1]) (by linarith [(abs_le.mp hA_bd).2])
  have hsupp_all : ∀ (k : ℕ) (c : ℝ), |c| ≤ Rz0 + 1 → ∀ x, R₀ < |x| →
      ψA x + (-1 : ℝ) * ψR ((x - c) / ((k : ℝ) + 2)⁻¹) = 0 := fun k c hc x hx ↦ by
    have hk := eta_inv_seq_mem_Ioo.1 k; have := abs_le.mp hc; have := abs_le.mp hA_bd
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx
      rw [hψA_lo x (by linarith), hψR_lo _ ((div_le_iff₀ hk.1).mpr (by nlinarith [hk.2]))]; ring
    · rw [abs_of_nonneg hp] at hx
      rw [hψA_hi x (by linarith), hψR_hi _ ((le_div_iff₀ hk.1).mpr (by nlinarith [hk.2]))]; ring
  obtain ⟨B, Cf, hB, hCf, hpt_bd, _⟩ := ae_bounds_of_mem_Icc hf_cont hρ_mem
  have hdz_int := ac_deriv_integrableOn ht₀T.le hz_ac
  obtain ⟨hRp, hR_lim, hR_weak⟩ := weakSol_kernel_bump_step hf_cont hρ hρ_mem hB hCf hpt_bd htv_ae
    ht₀ ht₀T hz_ac hdz_int hz_bd (by dsimp [R₀]; linarith) hψA_cd hψA_bd hsupp_dψA hψR_cd hψR_rg
    hψR_lo hψR_hi hdψR_ts1 (σ := -1) (by norm_num) hsupp_all
  let M₀ : ℝ → ℝ := fun s ↦ (∫ x in Icc (A - 1) A, ρ s x * ψA x) + ∫ x in Icc A (z s), ρ s x
  let G₀ : ℝ → ℝ := fun s ↦ ∫ x : ℝ, f (ρ s x) * deriv ψA x
  have hG₀_int : IntegrableOn G₀ (Icc t₀ T) volume := by
    simpa only [one_mul] using integrableOn_flux_deriv_cutoff hf_cont hρ_lp hρ_mem hCf
      (fun y hy ↦ (hpt_bd y hy).2) ht₀ (b := T) (χ := fun _ ↦ 1) contDiff_const hψA_cd hsupp_dψA
  let η : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hweak_id : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo t₀ T →
      (∫ s in Icc t₀ T, deriv χ s * M₀ s) + ∫ s in Icc t₀ T, χ s * G₀ s = 0 :=
    fun χ hχ_cd hχ_cs hχ_ts ↦ by
      obtain ⟨Cχ0, Cdχ0, hCχ0, hCdχ0, hCχ_bd, hCdχ_bd⟩ := contDiff_compact_bounds hχ_cd hχ_cs
      have hMk_lim : ∀ᵐ s ∂volume.restrict (Icc t₀ T), Tendsto
          (fun k ↦ ∫ x : ℝ, ρ s x * (ψA x + (-1 : ℝ) * ψR ((x - z s) / η k))) atTop (𝓝 (M₀ s)) := by
        filter_upwards [ae_slice_Icc hρ_lp hρ_mem (b := T) ht₀,
          ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
        let target : ℝ → ℝ := (Ico (A - 1) (z s)).indicator fun x ↦ ρ s x * ψA x
        have hM₀_eq : M₀ s = ∫ x : ℝ, target x := by
          have hi := integrableOn_mul_bdd (K := Icc (A - 1) (z s)) isCompact_Icc hloc
            hψA_cd.continuous hψA_bd
          rw [integral_indicator measurableSet_Ico,
            ← Ico_union_Ico_eq_Ico (by linarith : A - 1 ≤ A) (hAz s hs),
            setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.1).false)
              measurableSet_Ico (hi.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_right
                (hAz s hs)))) (hi.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_left
                (by linarith)))),
            setIntegral_congr_set Ico_ae_eq_Icc, setIntegral_congr_set Ico_ae_eq_Icc,
            show ∫ x in Icc A (z s), ρ s x * ψA x = ∫ x in Icc A (z s), ρ s x from
              setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by rw [hψA_hi x hx.1, mul_one]]
        rw [hM₀_eq]; refine tendsto_integral_of_dominated_convergence
          (fun x ↦ (Icc (-R₀) R₀).indicator (fun _ ↦ 2 * B) x)
          (fun k ↦ ((hRp k).2.2.2.2.2 hs hloc hmem).aestronglyMeasurable)
          ((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
            measurableSet_Icc) (fun k ↦ (hRp k).2.2.2.2.1 hs hmem) ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (z s))] with x hx_ne
        rcases lt_or_gt_of_ne hx_ne with hlt | hgt
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
          dsimp only [η]
          rw [hψR_lo0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
            (eta_inv_seq_mem_Ioo.1 k).1.le)]
          by_cases h1 : x < A - 1
          · rw [show target x = 0 from indicator_of_notMem (fun h ↦ by linarith [h.1]) _,
              hψA_lo x h1.le]; ring
          · rw [show target x = ρ s x * ψA x from
              indicator_of_mem (s := Ico (A - 1) (z s)) ⟨not_lt.mp h1, hlt⟩ _]; ring
        · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eta_inv_seq_mem_Ioo.2.eventually
            (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hgt))))
          rw [show target x = 0 from indicator_of_notMem (fun h ↦ by linarith [h.2]) _]
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
          dsimp only [η]
          rw [hψA_hi x ((hAz s hs).trans hgt.le), hψR_hi _ ((le_div_iff₀
            (eta_inv_seq_mem_Ioo.1 k).1).mpr (by rw [one_mul]; exact (hK k hk).le))]; ring
      have hM_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ Cdχ0 * (2 * R₀ * (2 * B)))
        (fun k ↦ ((contDiff_continuous_deriv hχ_cd).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self).mul (hRp k).1)
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) (fun k ↦ (hRp k).2.1.mono fun s hs ↦ by
          dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCdχ_bd s) hs (abs_nonneg _) hCdχ0)
        (hMk_lim.mono fun _ hs ↦ tendsto_const_nhds.mul hs)
      have herr_lim : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
          Tendsto (fun k ↦ kernelDerivErr f ρ z ψR (-1) (η k) s) atTop (𝓝 0) := by
        have hfil : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
            deriv z s = w (essRightTrace (ρ s) (z s)) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          exact (ae_essTraces_eq_along_filippovTrajectory hw_cont hw_anti hρ hm_ρ hρ_mem
            htv_ae ht₀ ht₀T hz).mono fun _ h ↦ h.2.2
        filter_upwards [hR_lim, hfil] with s hs hds
        rw [hR_int0, hR_int1, mul_zero, mul_one, zero_add] at hs
        rwa [show (-1 : ℝ) * (f (essRightTrace (ρ s) (z s)) -
            deriv z s * essRightTrace (ρ s) (z s)) = 0 by
          dsimp [f]; rw [trafficFlux_apply, hds]; ring] at hs
      have hdom_G : IntegrableOn (fun s ↦ Cχ0 * (|G₀ s| +
          ((Cf * ∫ y, |deriv ψR y|) + (B * ∫ y, |deriv ψR y|) * |deriv z s|))) (Icc t₀ T) volume :=
        (((hG₀_int.abs.add ((integrableOn_const isCompact_Icc.measure_lt_top.ne).add
          (hdz_int.abs.const_mul _))).const_mul Cχ0).congr (ae_of_all _ fun _ ↦ rfl))
      have hG_lim := tendsto_integral_of_dominated_convergence _
        (fun k ↦ (hχ_cd.continuous.aestronglyMeasurable.mono_measure
          Measure.restrict_le_self).mul (hG₀_int.aestronglyMeasurable.add (hRp k).2.2.1))
        hdom_G
        (fun k ↦ (hRp k).2.2.2.1.mono fun s hs ↦ by
          dsimp only [Pi.mul_apply, Pi.add_apply] at hs ⊢; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCχ_bd s) ((abs_add_le _ _).trans (add_le_add le_rfl hs))
            (abs_nonneg _) hCχ0)
        (herr_lim.mono fun _ hs ↦ by
          simpa only [Pi.mul_apply, Pi.add_apply, add_zero] using
            tendsto_const_nhds.mul (tendsto_const_nhds.add hs))
      exact tendsto_nhds_unique ((hM_lim.add hG_lim).congr' (Eventually.of_forall fun k ↦
        (hR_weak χ hχ_cd hχ_cs hχ_ts k).1)) tendsto_const_nhds
  have hM₀_cont : ContinuousOn M₀ (Icc t₀ T) := by
    intro t ht; have ht_pos : 0 < t := ht₀.trans_le ht.1
    let K : Set ℝ := Icc (A - 1) (max Rz0 A); have hρt_loc := hρ_sol.locallyIntegrable ht_pos.le
    have hprim := intervalIntegral.continuous_primitive (fun _ _ ↦
      (hρt_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) A
    have hd_lim : Tendsto (fun s ↦ |(∫ x in A..(z s), ρ t x) - (∫ x in A..(z t), ρ t x)| +
        2 * ∫ x in K, |ρ s x - ρ t x|) (𝓝[Icc t₀ T] t) (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero, mul_zero, add_zero] using
        ((hprim.continuousAt.tendsto.comp (hcz t ht)).sub
          (tendsto_const_nhds (x := ∫ x in A..(z t), ρ t x))).abs.add
          (((kruzkov1D_tendsto_l1_Icc_loc hρ_sol ht_pos.le).2 ht_pos |>.mono_left
            nhdsWithin_le_nhds).const_mul 2)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ((hd_lim.eventually (gt_mem_nhds hε)).and
      self_mem_nhdsWithin).mono fun s ⟨hsd, hs⟩ ↦ ?_
    rw [Real.dist_eq]; have hρs_loc := hρ_sol.locallyIntegrable (ht₀.le.trans hs.1)
    have hi_abs : IntegrableOn (fun x ↦ |ρ s x - ρ t x|) K volume :=
      ((hρs_loc.sub hρt_loc).integrableOn_isCompact isCompact_Icc).abs
    have hi_s := integrableOn_mul_bdd (K := Icc (A - 1) A) isCompact_Icc hρs_loc
      hψA_cd.continuous hψA_bd
    have hi_t := integrableOn_mul_bdd (K := Icc (A - 1) A) isCompact_Icc hρt_loc
      hψA_cd.continuous hψA_bd
    have h1a : |(∫ x in Icc (A - 1) A, ρ s x * ψA x) -
          (∫ x in Icc (A - 1) A, ρ t x * ψA x)| ≤
        ∫ x in Icc (A - 1) A, ‖(ρ s x * ψA x) - (ρ t x * ψA x)‖ := by
      rw [← integral_sub hi_s hi_t, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have h1 : |(∫ x in Icc (A - 1) A, ρ s x * ψA x) -
          (∫ x in Icc (A - 1) A, ρ t x * ψA x)| ≤ ∫ x in K, |ρ s x - ρ t x| :=
      h1a.trans ((setIntegral_mono_on (hi_s.sub hi_t).norm
          (hi_abs.mono_set (Icc_subset_Icc_right (le_max_right _ _))) measurableSet_Icc
          fun x _ ↦ by
            dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hψA_bd x)).trans
          (setIntegral_mono_set hi_abs (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_right (le_max_right _ _)))))
    have h2 : |(∫ x in Icc A (z s), ρ s x) - (∫ x in Icc A (z t), ρ t x)| ≤
        |(∫ x in A..(z s), ρ t x) - (∫ x in A..(z t), ρ t x)| + ∫ x in K, |ρ s x - ρ t x| := by
      rw [show ∫ x in Icc A (z s), ρ s x = (∫ x in Icc A (z s), (ρ s x - ρ t x)) +
            ∫ x in A..(z s), ρ t x by
          rw [intervalIntegral.integral_of_le (hAz s hs), setIntegral_congr_set Ioc_ae_eq_Icc,
            integral_sub (hρs_loc.integrableOn_isCompact isCompact_Icc)
              (hρt_loc.integrableOn_isCompact isCompact_Icc)]; ring,
        show ∫ x in Icc A (z t), ρ t x = ∫ x in A..(z t), ρ t x by
          rw [intervalIntegral.integral_of_le (hAz t ht), setIntegral_congr_set Ioc_ae_eq_Icc],
        add_sub_assoc]
      have hsub := (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _ :
          |∫ x in Icc A (z s), (ρ s x - ρ t x)| ≤ _).trans (setIntegral_mono_set hi_abs
        (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall (Icc_subset_Icc (by linarith)
          (((le_abs_self _).trans (hz_bd s hs)).trans (le_max_left _ _)))))
      linarith [abs_add_le (∫ x in Icc A (z s), (ρ s x - ρ t x))
        ((∫ x in A..(z s), ρ t x) - ∫ x in A..(z t), ρ t x)]
    have htri : |M₀ s - M₀ t| ≤ |(∫ x in Icc (A - 1) A, ρ s x * ψA x) -
          (∫ x in Icc (A - 1) A, ρ t x * ψA x)| +
        |(∫ x in Icc A (z s), ρ s x) - (∫ x in Icc A (z t), ρ t x)| := by
      dsimp [M₀]; rw [add_sub_add_comm]; exact abs_add_le _ _
    linarith
  let F : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, (Icc t₀ T).indicator G₀ s
  have hF_eq : ∀ t ∈ Icc t₀ T, F t = ∫ s in t₀..t, G₀ s := fun t ht ↦
    intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      exact indicator_of_mem (s := Icc t₀ T) ⟨hs.1.le, hs.2.trans ht.2⟩ G₀)
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _ ↦ (hG₀_int.integrable_indicator measurableSet_Icc).intervalIntegrable) t₀
  let H : ℝ → ℝ := fun t ↦ M₀ t - F t
  have hH_const := continuousOn_const_of_integral_deriv_eq_zero ht₀T (H := H)
    (hM₀_cont.sub hF_cont.continuousOn) fun χ hχ_cd hχ_cs hχ_ts ↦ by
      have hdχ_c := contDiff_continuous_deriv hχ_cd
      have hfub := integral_deriv_mul_primitive_eq_neg hG₀_int hχ_cd hχ_ts
      have hsub : ∫ s in Ioo t₀ T, deriv χ s * H s =
          (∫ s in Ioo t₀ T, deriv χ s * M₀ s) - ∫ s in Ioo t₀ T, deriv χ s * F s := by
        dsimp [H]; simp_rw [mul_sub]
        exact integral_sub (((hdχ_c.continuousOn.mul hM₀_cont).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (((hdχ_c.continuousOn.mul hF_cont.continuousOn).integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
      rw [hsub, hfub, setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Icc]
      linarith [hweak_id χ hχ_cd hχ_cs hχ_ts]
  intro t ht; have ht0 := hH_const t ht; dsimp only [H] at ht0
  rw [hF_eq t ht, hF_eq t₀ ⟨le_rfl, ht₀T.le⟩, intervalIntegral.integral_same, sub_zero] at ht0
  dsimp only [M₀] at ht0; linarith

/-- **Converse Lagrangian mass balance (right-trace velocity identity)**: if an absolutely
continuous curve `z` on `[t₀, T]` bounded below by `A` preserves the weighted Lagrangian mass
`(∫ x in Icc (A - 1) A, ρ s x * ψA x) + ∫ x in Icc A (z s), ρ s x` up to the boundary-flux
integral `C₀ + ∫ u in t₀..s, ∫ x, f (ρ u x) * deriv ψA x`, then at almost every `s ∈ (t₀, T)` one
has `essRightTrace (ρ s) (z s) ∈ Icc m_ρ 1` and
`f (essRightTrace (ρ s) (z s)) = deriv z s * essRightTrace (ρ s) (z s)`. -/
theorem ae_flux_eq_deriv_mul_essRightTrace_of_mass_conservation {f : ℝ → ℝ}
    (hf_cont : Continuous f) {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D f ρ₀ ρ) {m_ρ : ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), ρ p.1 p.2 ∈ Icc m_ρ 1)
    (htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T) {z : ℝ → ℝ}
    (hz_ac : ODE.IsAbsolutelyContinuousOn z t₀ T) {A : ℝ} (hAz : ∀ s ∈ Icc t₀ T, A ≤ z s)
    {ψA : ℝ → ℝ} (hψA_cd : ContDiff ℝ ∞ ψA) (hψA_rg : ∀ x, 0 ≤ ψA x ∧ ψA x ≤ 1)
    (hψA_lo : ∀ x ≤ A - 1, ψA x = 0) (hψA_hi : ∀ x ≥ A, ψA x = 1)
    (hdψA_ts : tsupport (deriv ψA) ⊆ Ioo (A - 1) A) {C₀ : ℝ}
    (hmass : ∀ s ∈ Icc t₀ T, (∫ x in Icc (A - 1) A, ρ s x * ψA x) + (∫ x in Icc A (z s), ρ s x) =
      C₀ + ∫ u in t₀..s, ∫ x : ℝ, f (ρ u x) * deriv ψA x) :
    ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
      essRightTrace (ρ s) (z s) ∈ Icc m_ρ 1 ∧
        f (essRightTrace (ρ s) (z s)) = deriv z s * essRightTrace (ρ s) (z s) := by
  have hρ : IsScalarWeakSol1D f ρ := IsKruzkovEntropySolution1D.isScalarWeakSol1D hf_cont hρ_sol
  have hρ_lp := (isScalarWeakSol1D_iff.mp hρ).1
  obtain ⟨_, ψR, _, hψR_cd, _, hψR_rg, _, _, hψR_lo0, hψR_hi, _, hdψR_ts, _, _,
    _, _, hR_int0, hR_int1⟩ := exists_left_right_antideriv_bumps
  have hψR_lo : ∀ y ≤ -1, ψR y = 0 := fun y hy ↦ hψR_lo0 y (by linarith)
  have hψA_bd : ∀ x, |ψA x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hψA_rg x).1], (hψA_rg x).2⟩
  have hdψR_ts1 : tsupport (deriv ψR) ⊆ Ioo (-1) 1 :=
    hdψR_ts.trans fun y hy ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans hy.1, hy.2⟩
  obtain ⟨Rz, hRz_mem⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz_ac.continuousOn ht₀T.le)
  let Rz0 : ℝ := max Rz (max |A| 0); let R₀ : ℝ := Rz0 + 3
  have hz_bd : ∀ s ∈ Icc t₀ T, |z s| ≤ Rz0 := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hRz_mem s hs).trans (le_max_left _ _)
  have hA_bd : |A| ≤ Rz0 := (le_max_left _ _).trans (le_max_right _ _)
  have hsupp_dψA := deriv_eq_zero_of_tsupport_Ioo_abs (R := R₀) hdψA_ts
    (by linarith [(abs_le.mp hA_bd).1]) (by linarith [(abs_le.mp hA_bd).2])
  have hsupp_all : ∀ (k : ℕ) (c : ℝ), |c| ≤ Rz0 + 1 → ∀ x, R₀ < |x| →
      ψA x + (-1 : ℝ) * ψR ((x - c) / ((k : ℝ) + 2)⁻¹) = 0 := fun k c hc x hx ↦ by
    have hk := eta_inv_seq_mem_Ioo.1 k; have := abs_le.mp hc; have := abs_le.mp hA_bd
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx
      rw [hψA_lo x (by linarith), hψR_lo _ ((div_le_iff₀ hk.1).mpr (by nlinarith [hk.2]))]; ring
    · rw [abs_of_nonneg hp] at hx
      rw [hψA_hi x (by linarith), hψR_hi _ ((le_div_iff₀ hk.1).mpr (by nlinarith [hk.2]))]; ring
  obtain ⟨B, Cf, hB, hCf, hpt_bd, _⟩ := ae_bounds_of_mem_Icc hf_cont hρ_mem
  have hdz_int := ac_deriv_integrableOn ht₀T.le hz_ac
  obtain ⟨hRp, hR_lim, hR_weak⟩ := weakSol_kernel_bump_step hf_cont hρ hρ_mem hB hCf hpt_bd htv_ae
    ht₀ ht₀T hz_ac hdz_int hz_bd (by dsimp [R₀]; linarith) hψA_cd hψA_bd hsupp_dψA hψR_cd hψR_rg
    hψR_lo hψR_hi hdψR_ts1 (σ := -1) (by norm_num) hsupp_all
  let M₀ : ℝ → ℝ := fun s ↦ (∫ x in Icc (A - 1) A, ρ s x * ψA x) + ∫ x in Icc A (z s), ρ s x
  let G₀ : ℝ → ℝ := fun s ↦ ∫ x : ℝ, f (ρ s x) * deriv ψA x
  have hG₀_int : IntegrableOn G₀ (Icc t₀ T) volume := by
    simpa only [one_mul] using integrableOn_flux_deriv_cutoff hf_cont hρ_lp hρ_mem hCf
      (fun y hy ↦ (hpt_bd y hy).2) ht₀ (b := T) (χ := fun _ ↦ 1) contDiff_const hψA_cd hsupp_dψA
  let η : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let g : ℝ → ℝ := fun s ↦ -(f (essRightTrace (ρ s) (z s)) - deriv z s * essRightTrace (ρ s) (z s))
  let gR : ℕ → ℝ → ℝ := fun k s ↦ kernelDerivErr f ρ z ψR (-1) (η k) s
  have hG_lim_Icc : ∀ᵐ s ∂volume.restrict (Icc t₀ T), Tendsto (fun k ↦ gR k s) atTop (𝓝 (g s)) := by
    filter_upwards [hR_lim] with s hs
    rw [hR_int0, hR_int1, mul_zero, mul_one, zero_add] at hs
    exact hs.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq (by simp [g])
  have hint_zero : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo t₀ T →
      ∫ s in Ioo t₀ T, χ s * g s = 0 := fun χ hχ_cd hχ_cs hχ_ts ↦ by
    obtain ⟨Cχ0, Cdχ0, hCχ0, hCdχ0, hCχ_bd, hCdχ_bd⟩ := contDiff_compact_bounds hχ_cd hχ_cs
    have hMk_lim : ∀ᵐ s ∂volume.restrict (Icc t₀ T), Tendsto
        (fun k ↦ ∫ x : ℝ, ρ s x * (ψA x + (-1 : ℝ) * ψR ((x - z s) / η k))) atTop (𝓝 (M₀ s)) := by
      filter_upwards [ae_slice_Icc hρ_lp hρ_mem (b := T) ht₀,
        ae_restrict_mem measurableSet_Icc] with s ⟨hloc, hmem⟩ hs
      let target : ℝ → ℝ := (Ico (A - 1) (z s)).indicator fun x ↦ ρ s x * ψA x
      have hM₀_eq : M₀ s = ∫ x : ℝ, target x := by
        have hi := integrableOn_mul_bdd (K := Icc (A - 1) (z s)) isCompact_Icc hloc
          hψA_cd.continuous hψA_bd
        rw [integral_indicator measurableSet_Ico,
          ← Ico_union_Ico_eq_Ico (by linarith : A - 1 ≤ A) (hAz s hs),
          setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.1).false)
            measurableSet_Ico (hi.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_right
              (hAz s hs)))) (hi.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_left
              (by linarith)))),
          setIntegral_congr_set Ico_ae_eq_Icc, setIntegral_congr_set Ico_ae_eq_Icc,
          show ∫ x in Icc A (z s), ρ s x * ψA x = ∫ x in Icc A (z s), ρ s x from
            setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by rw [hψA_hi x hx.1, mul_one]]
      rw [hM₀_eq]; refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (Icc (-R₀) R₀).indicator (fun _ ↦ 2 * B) x)
        (fun k ↦ ((hRp k).2.2.2.2.2 hs hloc hmem).aestronglyMeasurable)
        ((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
          measurableSet_Icc) (fun k ↦ (hRp k).2.2.2.2.1 hs hmem) ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (z s))] with x hx_ne
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp only [η]
        rw [hψR_lo0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (eta_inv_seq_mem_Ioo.1 k).1.le)]
        by_cases h1 : x < A - 1
        · rw [show target x = 0 from indicator_of_notMem (fun h ↦ by linarith [h.1]) _,
            hψA_lo x h1.le]; ring
        · rw [show target x = ρ s x * ψA x from
            indicator_of_mem (s := Ico (A - 1) (z s)) ⟨not_lt.mp h1, hlt⟩ _]; ring
      · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eta_inv_seq_mem_Ioo.2.eventually
          (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hgt))))
        rw [show target x = 0 from indicator_of_notMem (fun h ↦ by linarith [h.2]) _]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
        dsimp only [η]
        rw [hψA_hi x ((hAz s hs).trans hgt.le), hψR_hi _ ((le_div_iff₀
          (eta_inv_seq_mem_Ioo.1 k).1).mpr (by rw [one_mul]; exact (hK k hk).le))]; ring
    have hM_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ Cdχ0 * (2 * R₀ * (2 * B)))
      (fun k ↦ ((contDiff_continuous_deriv hχ_cd).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).mul (hRp k).1)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) (fun k ↦ (hRp k).2.1.mono fun s hs ↦ by
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCdχ_bd s) hs (abs_nonneg _) hCdχ0)
      (hMk_lim.mono fun _ hs ↦ tendsto_const_nhds.mul hs)
    have hdom_G : IntegrableOn (fun s ↦ Cχ0 * (|G₀ s| +
        ((Cf * ∫ y, |deriv ψR y|) + (B * ∫ y, |deriv ψR y|) * |deriv z s|))) (Icc t₀ T) volume :=
      (((hG₀_int.abs.add ((integrableOn_const isCompact_Icc.measure_lt_top.ne).add
        (hdz_int.abs.const_mul _))).const_mul Cχ0).congr (ae_of_all _ fun _ ↦ rfl))
    have hG_lim := tendsto_integral_of_dominated_convergence _
      (fun k ↦ (hχ_cd.continuous.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).mul (hG₀_int.aestronglyMeasurable.add (hRp k).2.2.1))
      hdom_G
      (fun k ↦ (hRp k).2.2.2.1.mono fun s hs ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply] at hs ⊢; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCχ_bd s) ((abs_add_le _ _).trans (add_le_add le_rfl hs))
          (abs_nonneg _) hCχ0)
      (hG_lim_Icc.mono fun _ hs ↦ tendsto_const_nhds.mul (tendsto_const_nhds.add hs))
    have h0 := tendsto_nhds_unique ((hM_lim.add hG_lim).congr' (Eventually.of_forall fun k ↦
      (hR_weak χ hχ_cd hχ_cs hχ_ts k).1)) tendsto_const_nhds
    let F : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, (Icc t₀ T).indicator G₀ u
    have hF_cont : Continuous F := intervalIntegral.continuous_primitive
      (fun _ _ ↦ (hG₀_int.integrable_indicator measurableSet_Icc).intervalIntegrable) t₀
    have hM₀_eq_CF : ∀ s ∈ Icc t₀ T, M₀ s = C₀ + F s := fun s hs ↦ by
      dsimp only [M₀]; rw [hmass s hs]; congr 1; symm
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
        rw [uIoc_of_le hs.1] at hu
        exact indicator_of_mem (s := Icc t₀ T) ⟨hu.1.le, hu.2.trans hs.2⟩ G₀)
    have hdχ_c := contDiff_continuous_deriv hχ_cd
    have hM₀_ibp : ∫ s in Icc t₀ T, deriv χ s * M₀ s = -∫ s in Icc t₀ T, χ s * G₀ s := by
      have h1 : ∫ s in Icc t₀ T, deriv χ s * M₀ s =
          ∫ s in Ioo t₀ T, (deriv χ s * C₀ + deriv χ s * F s) := by
        rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hM₀_eq_CF s (Ioo_subset_Icc_self hs), mul_add]
      have hC_zero : ∫ s in Ioo t₀ T, deriv χ s * C₀ = 0 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht₀T.le,
          intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ contDiff_hasDerivAt hχ_cd s)
            (hdχ_c.intervalIntegrable t₀ T),
          image_eq_zero_of_notMem_tsupport fun hm ↦ (hχ_ts hm).2.ne rfl,
          image_eq_zero_of_notMem_tsupport fun hm ↦ (hχ_ts hm).1.ne' rfl]; ring
      have hi1 : IntegrableOn (fun s ↦ deriv χ s * C₀) (Ioo t₀ T) volume :=
        (((hdχ_c.continuousOn (s := Icc t₀ T)).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self).mul_const C₀
      have hi2 : IntegrableOn (fun s ↦ deriv χ s * F s) (Ioo t₀ T) volume :=
        (((hdχ_c.mul hF_cont).continuousOn (s := Icc t₀ T)).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hadd := integral_add hi1 hi2
      rw [h1, hadd, hC_zero, zero_add,
        integral_deriv_mul_primitive_eq_neg hG₀_int hχ_cd hχ_ts,
        setIntegral_congr_set Ioo_ae_eq_Icc]
    have htv_Icc : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_of_ae_restrict_of_subset
        (fun _ (hs : _ ∈ Ioo t₀ T) ↦ mem_Ioi.mpr (ht₀.trans hs.1)) htv_ae
    have hg_int_Icc : IntegrableOn (fun s ↦ χ s * g s) (Icc t₀ T) volume := by
      refine Integrable.mono' (((integrableOn_const (C := Cf) isCompact_Icc.measure_lt_top.ne).add
          (hdz_int.abs.const_mul B)).const_mul Cχ0)
        ((hχ_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hRp k).2.2.1) hG_lim_Icc)) ?_
      filter_upwards [ae_slice_Icc hρ_lp hρ_mem (b := T) ht₀, htv_Icc] with s ⟨hloc, hmem⟩ htv
      have htr := (exists_tendsto_essTraces_of_totalVariationOn_lt_top hloc htv (z s)).2.2
        m_ρ 1 hmem
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hCχ_bd s) ?_ (abs_nonneg _) hCχ0
      dsimp [g]; rw [abs_neg]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith [(hpt_bd _ htr.1).2,
        mul_le_mul_of_nonneg_left (hpt_bd _ htr.1).1 (abs_nonneg (deriv z s))]
    have hχG₀_int : IntegrableOn (fun s ↦ χ s * G₀ s) (Icc t₀ T) volume :=
      Integrable.mono' (hG₀_int.abs.const_mul Cχ0)
        ((hχ_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          hG₀_int.aestronglyMeasurable) (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hCχ_bd s) (abs_nonneg _))
    have hsplit : ∫ s in Icc t₀ T, χ s * (G₀ s + g s) =
        (∫ s in Icc t₀ T, χ s * G₀ s) + ∫ s in Icc t₀ T, χ s * g s := by
      rw [← integral_add hχG₀_int hg_int_Icc]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_add _ _ _
    rw [hM₀_ibp, hsplit] at h0
    rw [setIntegral_congr_set Ioo_ae_eq_Icc]; linarith
  have hs_slice_Icc := ae_slice_Icc hρ_lp hρ_mem (b := T) ht₀
  have hg_int_Ioo : IntegrableOn g (Ioo t₀ T) volume := by
    refine Integrable.mono' ((integrableOn_const (C := Cf) measure_Ioo_lt_top.ne).add
        ((hdz_int.mono_set Ioo_subset_Icc_self).abs.const_mul B))
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ (hRp k).2.2.1.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hG_lim_Icc)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hs_slice_Icc,
      ae_restrict_of_ae_restrict_of_subset
        (fun (s : ℝ) (hs : s ∈ Ioo t₀ T) ↦ mem_Ioi.mpr (ht₀.trans hs.1)) htv_ae]
      with s ⟨hloc, hmem⟩ htv
    have htr := (exists_tendsto_essTraces_of_totalVariationOn_lt_top hloc htv (z s)).2.2 m_ρ 1 hmem
    rw [Real.norm_eq_abs]; dsimp [g]; rw [abs_neg]
    refine (abs_sub _ _).trans ?_; rw [abs_mul]
    linarith [(hpt_bd _ htr.1).2,
      mul_le_mul_of_nonneg_left (hpt_bd _ htr.1).1 (abs_nonneg (deriv z s))]
  have hzero_ae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hg_int_Ioo.locallyIntegrableOn fun χ hχ_cd hχ_cs hχ_ts ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo t₀ T) fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hχ_ts hm)]]
      simpa only [smul_eq_mul] using hint_zero χ hχ_cd hχ_cs hχ_ts
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hzero_ae,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hs_slice_Icc,
    ae_restrict_of_ae_restrict_of_subset
      (fun (s : ℝ) (hs : s ∈ Ioo t₀ T) ↦ mem_Ioi.mpr (ht₀.trans hs.1)) htv_ae]
    with s hs ⟨hloc, hmem⟩ htv
  have htr := (exists_tendsto_essTraces_of_totalVariationOn_lt_top hloc htv (z s)).2.2 m_ρ 1 hmem
  dsimp [g] at hs; exact ⟨htr.1, by linarith⟩

end MassConservation

end Papers.arxiv_2307_14536
