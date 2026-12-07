module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v2), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2307_00906.Defs
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contact Fokker–Planck Integration by Parts and Stationary Network Equilibria

Weak-to-strong Fokker–Planck equivalences and stationary contact distributions (Amoroso /
generalized-gamma / inverse-gamma for $\delta > 0$, and log-normal for $\delta = 0$) in
Section 2.1 of Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for
opinion dynamics with social network contacts"*, `arXiv:2307.00906v2` (*Eur. J. Appl. Math.* 36
(2025), 264–290), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2307_00906.contactFokkerPlanckWeakRHS_eq_strong`,
  `contactFokkerPlanckWeakRHS_eq_strong_of_zeroFlux`, `contactDegenerateWeakRHS_eq_strong`,
  `contactDegenerateWeakRHS_eq_strong_of_zeroFlux`: weak-to-strong integration by parts on
  $(0, \infty)$ for compactly supported $C^2$ observables and general $C^2$ observables under
  zero-flux boundary conditions, plus `contactDegenerateWeakRHS_logNormal_id` witnessing the
  unbounded mean observable $\varphi(c) = c$.
* `Papers.arxiv_2307_00906.contactStationaryLHS_iff_ode`,
  `contactStationaryLHS_amorosoProfile`, `contactFokkerPlanckStrongRHS_amorosoProfile`,
  `eq_amorosoProfile_of_contactStationaryLHS_eq_zero`: unique Amoroso stationary state.
* `Papers.arxiv_2307_00906.amorosoProfile_eq_generalizedGammaPDFReal`,
  `amorosoProfile_one_eq_inverseGammaPDFReal`, `integral_amorosoProfile_Ioi_eq_one`: canonical
  `TauCeti.Probability` generalized-gamma / inverse-gamma representation and normalization.
* `Papers.arxiv_2307_00906.logNormalContactDensity_of_pos`,
  `logNormalContactDensity_stationaryODE`, `contactDegenerateStrongRHS_logNormalContactDensity`,
  `integrableOn_logNormalContactDensity`, `integral_logNormalContactDensity_Ioi_eq_one`,
  `integral_id_logNormalContactMeasure`, `variance_id_logNormalContactMeasure`: degenerate
  log-normal stationary state, unit mass, mean, and variance.

## Source correspondence

* Section 2.1 (`arxiv_v2.tex:210-318`): Eqs. (2.14)–(2.18) (`arxiv_v2.tex:254-276`),
  Eqs. (2.20)–(2.22) (`arxiv_v2.tex:294-314`).
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private lemma exists_Ioo_eventuallyEq_zero {φ : ℝ → ℝ}
    (hsupp : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi (0 : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ c, c ∉ Ioo a b → φ =ᶠ[𝓝 c] 0 := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 2, one_pos, one_lt_two, fun _ _ ↦
      notMem_tsupport_iff_eventuallyEq.mp (by simp [hemp])⟩
  · obtain ⟨m, hm_mem, hm_le⟩ := hsupp.exists_isLeast hne
    obtain ⟨M, hM_mem, hM_ge⟩ := hsupp.exists_isGreatest hne
    have hpos : 0 < m := ht hm_mem
    have hmM : m ≤ M := hm_le hM_mem
    refine ⟨m / 2, M + 1, half_pos hpos, by linarith, fun c hc ↦
      notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ ?_⟩
    have h1 : m ≤ c := hm_le hmem
    have h2 : c ≤ M := hM_ge hmem
    exact hc ⟨by linarith, by linarith⟩

private lemma integrableOn_mul_of_compact {g w : ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) (ht : tsupport g ⊆ Ioi (0 : ℝ)) (hw : ContinuousOn w (Ioi 0)) :
    IntegrableOn (fun c ↦ g c * w c) (Ioi 0) := by
  obtain ⟨a, b, ha, _, hzero⟩ := exists_Ioo_eventuallyEq_zero hsupp ht
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hc ↦ lt_of_lt_of_le ha hc.1
  exact (((hg.continuousOn.mul (hw.mono hsub)).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self).of_forall_sdiff_eq_zero measurableSet_Ioi fun c hc ↦ by
      simp [(hzero c fun h ↦ hc.2 ⟨h.1, h.2.le⟩).eq_of_nhds]

private lemma ibp_Ioi_compact_zero {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi (0 : ℝ))
    (hψ : ContDiffOn ℝ 1 ψ (Ioi 0)) :
    ∫ c in Ioi (0 : ℝ), deriv φ c * ψ c = -∫ c in Ioi (0 : ℝ), φ c * deriv ψ c := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_Ioo_eventuallyEq_zero hsupp ht
  have hφ0 : ∀ c, c ∉ Ioo a b → φ c = 0 := fun c hc ↦ (hzero c hc).eq_of_nhds
  have hdφ0 : ∀ c, c ∉ Ioo a b → deriv φ c = 0 := fun c hc ↦ by simpa using (hzero c hc).deriv_eq
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hc ↦ lt_of_lt_of_le ha hc.1
  have heq_int : ∀ (f : ℝ → ℝ), (∀ c, c ∉ Ioo a b → f c = 0) →
      ∫ c in Ioi (0 : ℝ), f c = ∫ c in a..b, f c := fun f hf0 ↦ by
    rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hc ↦ lt_trans ha hc.1) fun c hc ↦ hf0 c fun h ↦ hc.2 ⟨h.1, h.2.le⟩
  rw [heq_int _ (fun c hc ↦ by simp [hdφ0 c hc]), heq_int _ (fun c hc ↦ by simp [hφ0 c hc])]
  have hdφ_mem : ∀ c ∈ Set.uIcc a b, HasDerivAt φ (deriv φ c) c := fun c _ ↦
    (hφ.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hdψ_mem : ∀ c ∈ Set.uIcc a b, HasDerivAt ψ (deriv ψ c) c := fun c hc ↦
    ((hψ.contDiffAt (isOpen_Ioi.mem_nhds (ha.trans_le
      (by rcases mem_uIcc.mp hc with h | h <;> linarith [h.1])))).differentiableAt
        one_ne_zero).hasDerivAt
  have hcomm1 : (fun x ↦ deriv φ x * ψ x) = fun x ↦ ψ x * deriv φ x := by ext x; ring
  have hcomm2 : (fun x ↦ φ x * deriv ψ x) = fun x ↦ deriv ψ x * φ x := by ext x; ring
  rw [hcomm1, hcomm2, intervalIntegral.integral_mul_deriv_eq_deriv_mul hdψ_mem hdφ_mem
    (((hψ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).intervalIntegrable_of_Icc
      hab.le)
    ((hφ.continuous_deriv le_rfl).intervalIntegrable a b),
    hφ0 a (fun h ↦ lt_irrefl a h.1), hφ0 b (fun h ↦ lt_irrefl b h.2), mul_zero, mul_zero,
    sub_self, zero_sub]

private lemma weakToStrong_ibp (k₁ k₂ : ℝ) {w₁ w₂ φ : ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 1 w₁ (Ioi 0)) (hw₂ : ContDiffOn ℝ 2 w₂ (Ioi 0))
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi (0 : ℝ)) :
    (∫ c in Ioi (0 : ℝ), (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
      ∫ c in Ioi (0 : ℝ), φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
  have hd_hw₂ : ContDiffOn ℝ 1 (deriv w₂) (Ioi 0) := hw₂.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) φ from hφ)).2.2
  have hdφ_sup : HasCompactSupport (deriv φ) := hsupp.deriv
  have hdφ_t : tsupport (deriv φ) ⊆ Ioi 0 := tsupport_deriv_subset.trans ht
  have hint1 := (integrableOn_mul_of_compact (hφ.continuous_deriv (by norm_num)) hdφ_sup hdφ_t
    hw₁.continuousOn).const_mul (-k₁)
  have hint2 := (integrableOn_mul_of_compact (hdφ.continuous_deriv le_rfl) hdφ_sup.deriv
    (tsupport_deriv_subset.trans hdφ_t) hw₂.continuousOn).const_mul k₂
  have hint3 := (integrableOn_mul_of_compact hφ.continuous hsupp ht
    (hw₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).const_mul k₁
  have h2nd_cont : ContinuousOn (iteratedDeriv 2 w₂) (Ioi 0) :=
    (hd_hw₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).congr fun x _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hint4 := (integrableOn_mul_of_compact hφ.continuous hsupp ht h2nd_cont).const_mul k₂
  have hlhs : (fun c ↦ -k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c)) =
      fun c ↦ (-k₁) * (deriv φ c * w₁ c) + k₂ * (deriv (deriv φ) c * w₂ c) := by
    ext c; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hrhs : (fun c ↦ φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c)) =
      fun c ↦ k₁ * (φ c * deriv w₁ c) + k₂ * (φ c * iteratedDeriv 2 w₂ c) := by ext c; ring
  rw [hlhs, hrhs, integral_add hint1 hint2, integral_add hint3 hint4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ibp_Ioi_compact_zero hφ1 hsupp ht hw₁,
    ibp_Ioi_compact_zero hdφ hdφ_sup hdφ_t (hw₂.of_le (by norm_num)),
    ibp_Ioi_compact_zero hφ1 hsupp ht hd_hw₂]
  have h2_eq : ∫ c in Ioi (0 : ℝ), φ c * iteratedDeriv 2 w₂ c =
      ∫ c in Ioi (0 : ℝ), φ c * deriv (deriv w₂) c :=
    setIntegral_congr_fun measurableSet_Ioi fun c _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2_eq]; ring

private lemma tendsto_intervalIntegral_atTop_Ioi {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun b ↦ ∫ c in a..b, f c) atTop (𝓝 (∫ c in Ioi a, f c)) := by
  have ha0 : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha.le
  have hfa : IntegrableOn f (Ioi a) := hf.mono_set ha0
  have h_eq : ∀ᶠ b in atTop, ∫ c in a..b, f c = ∫ c in Ioi a, (Ioc a b).indicator f c := by
    filter_upwards [eventually_ge_atTop a] with b hab
    rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right fun _ (h : _ ∈ Ioc a b) ↦ h.1]
  refine (tendsto_integral_filter_of_dominated_convergence (fun c ↦ ‖f c‖) ?_ ?_ hfa.norm ?_).congr'
    (h_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [eventually_ge_atTop a] with b _
    exact (hfa.aestronglyMeasurable.indicator measurableSet_Ioc)
  · filter_upwards [eventually_ge_atTop a] with b _
    exact ae_of_all _ fun c ↦ norm_indicator_le_norm_self f c
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    have hev : ∀ᶠ b in atTop, (Ioc a b).indicator f c = f c := by
      filter_upwards [eventually_ge_atTop c] with b hcb
      exact indicator_of_mem (mem_Ioc.mpr ⟨hc, hcb⟩) f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun a ↦ ∫ c in Ioi a, f c) (𝓝[>] 0) (𝓝 (∫ c in Ioi 0, f c)) := by
  have h_eq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∫ c in Ioi a, f c = ∫ c in Ioi (0 : ℝ), (Ioi a).indicator f c := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi ha.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun c ↦ ‖f c‖) ?_ ?_ hf.norm ?_).congr'
    (h_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [self_mem_nhdsWithin] with a _
    exact hf.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with a _
    exact ae_of_all _ fun c ↦ norm_indicator_le_norm_self f c
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with c (hc : 0 < c)
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Ioi a).indicator f c = f c := by
      filter_upwards [Ioo_mem_nhdsGT hc] with a ha
      exact indicator_of_mem ha.2 f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma weakToStrong_ibp_of_zeroFlux (k₁ k₂ : ℝ) {w₁ w₂ φ : ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 1 w₁ (Ioi 0)) (hw₂ : ContDiffOn ℝ 2 w₂ (Ioi 0))
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hIntW : IntegrableOn (fun c ↦ -k₁ * (deriv φ c * w₁ c) +
      k₂ * (iteratedDeriv 2 φ c * w₂ c)) (Ioi 0))
    (hIntS : IntegrableOn (fun c ↦ φ c * (k₁ * deriv w₁ c +
      k₂ * iteratedDeriv 2 w₂ c)) (Ioi 0))
    (hFlux0 : Tendsto (fun c ↦ φ c * (k₁ * w₁ c + k₂ * deriv w₂ c)) (𝓝[>] 0) (𝓝 0))
    (hFluxTop : Tendsto (fun c ↦ φ c * (k₁ * w₁ c + k₂ * deriv w₂ c)) atTop (𝓝 0))
    (hDiff0 : Tendsto (fun c ↦ deriv φ c * w₂ c) (𝓝[>] 0) (𝓝 0))
    (hDiffTop : Tendsto (fun c ↦ deriv φ c * w₂ c) atTop (𝓝 0)) :
    (∫ c in Ioi (0 : ℝ), (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
      ∫ c in Ioi (0 : ℝ), φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
  let B : ℝ → ℝ := fun c ↦ k₂ * (deriv φ c * w₂ c) - φ c * (k₁ * w₁ c + k₂ * deriv w₂ c)
  have hB0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa [B] using (tendsto_const_nhds.mul hDiff0).sub hFlux0
  have hBTop : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (tendsto_const_nhds.mul hDiffTop).sub hFluxTop
  have hφ1 : ContDiffOn ℝ 1 φ (Ioi 0) := hφ.of_le (by norm_num)
  have hdφ : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdw₂ : ContDiffOn ℝ 1 (deriv w₂) (Ioi 0) := hw₂.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h_ab : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ c in a..b, (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
        B b - B a + ∫ c in a..b, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
    intro a b ha hab
    have hsub : Set.uIcc a b ⊆ Ioi 0 := by
      rw [Set.uIcc_of_le hab]; exact fun _ hx ↦ ha.trans_le hx.1
    have hibp : ∀ {u g : ℝ → ℝ}, ContDiffOn ℝ 1 u (Ioi 0) → ContDiffOn ℝ 1 g (Ioi 0) →
        ∫ c in a..b, deriv u c * g c = (u b * g b - u a * g a) - ∫ c in a..b, u c * deriv g c := by
      intro u g hu hg
      have hdu : ∀ c ∈ Set.uIcc a b, HasDerivAt u (deriv u c) c := fun c hc ↦
        ((hu.contDiffAt (isOpen_Ioi.mem_nhds (hsub hc))).differentiableAt one_ne_zero).hasDerivAt
      have hdg : ∀ c ∈ Set.uIcc a b, HasDerivAt g (deriv g c) c := fun c hc ↦
        ((hg.contDiffAt (isOpen_Ioi.mem_nhds (hsub hc))).differentiableAt one_ne_zero).hasDerivAt
      have hcomm1 : (fun x ↦ deriv u x * g x) = fun x ↦ g x * deriv u x := by ext x; ring
      have hcomm2 : (fun x ↦ u x * deriv g x) = fun x ↦ deriv g x * u x := by ext x; ring
      rw [hcomm1, hcomm2, intervalIntegral.integral_mul_deriv_eq_deriv_mul hdg hdu
        (((hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).intervalIntegrable)
        (((hu.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).intervalIntegrable)]
      ring
    have h1 := hibp hφ1 hw₁
    have h2 := hibp hdφ (hw₂.of_le (by norm_num))
    have h3 := hibp hφ1 hdw₂
    have hi1 : IntervalIntegrable (fun c ↦ deriv φ c * w₁ c) volume a b :=
      (((hφ1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mul hw₁.continuousOn).mono
        hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun c ↦ iteratedDeriv 2 φ c * w₂ c) volume a b := by
      have heq : EqOn (fun c ↦ iteratedDeriv 2 φ c * w₂ c) (fun c ↦ deriv (deriv φ) c * w₂ c)
          (Set.uIcc a b) := fun c _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((((hdφ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mul hw₂.continuousOn).mono
        hsub).intervalIntegrable).congr (fun c hc ↦ (heq (Set.uIoc_subset_uIcc hc)).symm)
    have hi3 : IntervalIntegrable (fun c ↦ φ c * deriv w₁ c) volume a b :=
      ((hφ1.continuousOn.mul (hw₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).mono
        hsub).intervalIntegrable
    have hi4 : IntervalIntegrable (fun c ↦ φ c * iteratedDeriv 2 w₂ c) volume a b := by
      have heq : EqOn (fun c ↦ φ c * iteratedDeriv 2 w₂ c) (fun c ↦ φ c * deriv (deriv w₂) c)
          (Set.uIcc a b) := fun c _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ1.continuousOn.mul (hdw₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).mono
        hsub).intervalIntegrable.congr (fun c hc ↦ (heq (Set.uIoc_subset_uIcc hc)).symm)
    have hL_split :
        (∫ c in a..b, (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
          -k₁ * (∫ c in a..b, deriv φ c * w₁ c) +
            k₂ * (∫ c in a..b, deriv (deriv φ) c * w₂ c) := by
      rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_congr fun c _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hR_split :
        (∫ c in a..b, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c)) =
          k₁ * (∫ c in a..b, φ c * deriv w₁ c) +
            k₂ * (∫ c in a..b, φ c * deriv (deriv w₂) c) := by
      have hfun : (fun c ↦ φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c)) =
          fun c ↦ k₁ * (φ c * deriv w₁ c) + k₂ * (φ c * iteratedDeriv 2 w₂ c) := by ext c; ring
      rw [hfun, intervalIntegral.integral_add (hi3.const_mul _) (hi4.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_congr fun c _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hL_split, hR_split, h1, h2, h3]
    dsimp only [B]; ring
  have h_a : ∀ {a : ℝ}, 0 < a →
      (∫ c in Ioi a, (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
        -B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
    intro a ha
    have hL := tendsto_intervalIntegral_atTop_Ioi ha hIntW
    have hR := (hBTop.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ B a) atTop (𝓝 (B a)))).add
      (tendsto_intervalIntegral_atTop_Ioi ha hIntS)
    have hR' : Tendsto (fun b ↦ B b - B a + ∫ c in a..b, φ c * (k₁ * deriv w₁ c +
        k₂ * iteratedDeriv 2 w₂ c)) atTop
        (𝓝 (-B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c))) := by
      simpa using hR
    have hEq : (fun b ↦ ∫ c in a..b, (-k₁ * (deriv φ c * w₁ c) +
          k₂ * (iteratedDeriv 2 φ c * w₂ c))) =ᶠ[atTop]
        fun b ↦ B b - B a + ∫ c in a..b, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
      filter_upwards [eventually_ge_atTop a] with b hab
      exact h_ab ha hab
    exact tendsto_nhds_unique (hL.congr' hEq) hR'
  have hL0 := tendsto_setIntegral_Ioi_nhdsGT_zero hIntW
  have hR0 : Tendsto (fun a ↦ -B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c +
      k₂ * iteratedDeriv 2 w₂ c)) (𝓝[>] 0)
      (𝓝 (∫ c in Ioi (0 : ℝ), φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c))) := by
    simpa using hB0.neg.add (tendsto_setIntegral_Ioi_nhdsGT_zero hIntS)
  have hEq0 : (fun a ↦ ∫ c in Ioi a, (-k₁ * (deriv φ c * w₁ c) +
        k₂ * (iteratedDeriv 2 φ c * w₂ c))) =ᶠ[𝓝[>] 0]
      fun a ↦ -B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact h_a ha
  exact tendsto_nhds_unique (hL0.congr' hEq0) hR0

/-- Weak-to-strong Fokker–Planck integration by parts for the $\delta > 0$ social-contact model on
smooth compactly supported test observables $\varphi \in C_c^2((0, \infty))$ and $C^2$ densities
$h$ on $(0, \infty)$. -/
theorem contactFokkerPlanckWeakRHS_eq_strong {μTilde nuTildeSq δ cBar : ℝ} (hcBar : cBar ≠ 0)
    {h φ : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Ioi 0)) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi (0 : ℝ)) :
    contactFokkerPlanckWeakRHS μTilde nuTildeSq δ cBar h φ =
      ∫ c in Ioi (0 : ℝ), φ c * contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar h c := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), x ≠ (0 : ℝ) := fun _ hx ↦ hx.ne'
  have hcdiv_ne : ∀ x ∈ Ioi (0 : ℝ), cBar / x ≠ (0 : ℝ) := fun _ hx ↦ div_ne_zero hcBar hx.ne'
  have hw₁ : ContDiffOn ℝ 1 (fun x : ℝ ↦ (1 - (cBar / x) ^ δ) * x ^ (1 + δ) * h x) (Ioi 0) :=
    ((contDiffOn_const.sub ((contDiffOn_const.div contDiffOn_id hpos).rpow_const_of_ne
      hcdiv_ne)).mul (contDiffOn_id.rpow_const_of_ne hpos)).mul (hh.of_le (by norm_num))
  have hw₂ : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ (2 + δ) * h x) (Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne hpos).mul hh
  rw [contactFokkerPlanckWeakRHS_def]
  have hlhs : (fun c ↦ (-deriv φ c * (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) +
        (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ (2 + δ)) * h c) =
      fun c ↦ -(μTilde / (2 * δ)) * (deriv φ c * ((1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c)) +
        (nuTildeSq / 2) * (iteratedDeriv 2 φ c * (c ^ (2 + δ) * h c)) := by ext c; ring
  have hrhs : (fun c ↦ φ c * contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar h c) =
      fun c ↦ φ c * ((μTilde / (2 * δ)) *
        deriv (fun x ↦ (1 - (cBar / x) ^ δ) * x ^ (1 + δ) * h x) c +
          (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ (2 + δ) * h x) c) := by
    ext c; rw [contactFokkerPlanckStrongRHS_def]
  rw [hlhs, hrhs]
  exact weakToStrong_ibp (μTilde / (2 * δ)) (nuTildeSq / 2) hw₁ hw₂ hφ hsupp ht

/-- General weak-to-strong Fokker–Planck integration by parts for the $\delta > 0$ social-contact
model on arbitrary $C^2((0, \infty))$ observables $\varphi$ (not necessarily compactly supported)
under zero-flux and vanishing diffusive boundary conditions at $c \to 0^+$ and $c \to \infty$
(`arxiv_v2.tex`, Eqs. (2.14)–(2.15), lines 254–262). -/
theorem contactFokkerPlanckWeakRHS_eq_strong_of_zeroFlux {μTilde nuTildeSq δ cBar : ℝ}
    (hcBar : cBar ≠ 0) {h φ : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Ioi 0))
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hIntW : IntegrableOn (fun c ↦ (-deriv φ c * (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) *
      c ^ (1 + δ) + (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ (2 + δ)) * h c) (Ioi 0))
    (hIntS : IntegrableOn (fun c ↦
      φ c * contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar h c) (Ioi 0))
    (hFlux0 : Tendsto (fun c ↦ φ c * contactStationaryLHS μTilde nuTildeSq δ cBar h c)
      (𝓝[>] 0) (𝓝 0))
    (hFluxTop : Tendsto (fun c ↦ φ c * contactStationaryLHS μTilde nuTildeSq δ cBar h c)
      atTop (𝓝 0))
    (hDiff0 : Tendsto (fun c ↦ deriv φ c * (c ^ (2 + δ) * h c)) (𝓝[>] 0) (𝓝 0))
    (hDiffTop : Tendsto (fun c ↦ deriv φ c * (c ^ (2 + δ) * h c)) atTop (𝓝 0)) :
    contactFokkerPlanckWeakRHS μTilde nuTildeSq δ cBar h φ =
      ∫ c in Ioi (0 : ℝ), φ c * contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar h c := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), x ≠ (0 : ℝ) := fun _ hx ↦ hx.ne'
  have hcdiv_ne : ∀ x ∈ Ioi (0 : ℝ), cBar / x ≠ (0 : ℝ) := fun _ hx ↦ div_ne_zero hcBar hx.ne'
  have hw₁ : ContDiffOn ℝ 1 (fun x : ℝ ↦ (1 - (cBar / x) ^ δ) * x ^ (1 + δ) * h x) (Ioi 0) :=
    ((contDiffOn_const.sub ((contDiffOn_const.div contDiffOn_id hpos).rpow_const_of_ne
      hcdiv_ne)).mul (contDiffOn_id.rpow_const_of_ne hpos)).mul (hh.of_le (by norm_num))
  have hw₂ : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ (2 + δ) * h x) (Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne hpos).mul hh
  rw [contactFokkerPlanckWeakRHS_def]
  have hlhs : (fun c ↦ (-deriv φ c * (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) +
        (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ (2 + δ)) * h c) =
      fun c ↦ -(μTilde / (2 * δ)) * (deriv φ c * ((1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c)) +
        (nuTildeSq / 2) * (iteratedDeriv 2 φ c * (c ^ (2 + δ) * h c)) := by ext c; ring
  have hrhs : (fun c ↦ φ c * contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar h c) =
      fun c ↦ φ c * ((μTilde / (2 * δ)) *
        deriv (fun x ↦ (1 - (cBar / x) ^ δ) * x ^ (1 + δ) * h x) c +
          (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ (2 + δ) * h x) c) := by
    ext c; rw [contactFokkerPlanckStrongRHS_def]
  have hflux_eq : (fun c ↦ φ c * ((μTilde / (2 * δ)) * ((1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c) +
        (nuTildeSq / 2) * deriv (fun x ↦ x ^ (2 + δ) * h x) c)) =
      fun c ↦ φ c * contactStationaryLHS μTilde nuTildeSq δ cBar h c := by
    ext c; rw [contactStationaryLHS_def]; ring
  rw [hlhs, hrhs]
  rw [hlhs] at hIntW
  rw [hrhs] at hIntS
  rw [← hflux_eq] at hFlux0 hFluxTop
  exact weakToStrong_ibp_of_zeroFlux (μTilde / (2 * δ)) (nuTildeSq / 2) hw₁ hw₂ hφ
    hIntW hIntS hFlux0 hFluxTop hDiff0 hDiffTop

/-- Reduction of the first-order stationary equation `contactStationaryLHS = 0` under the change
of variables $\rho(c) = c^{2+\delta} h(c)$ to the linear ODE
$\rho'(c) = -(\gamma/\delta)(1/c - \bar c^\delta / c^{1+\delta})\rho(c)$
($\gamma = \tilde\mu/\tilde\nu^2$). -/
theorem contactStationaryLHS_iff_ode {μTilde nuTildeSq δ cBar c : ℝ} (hnu : nuTildeSq ≠ 0)
    (hδ : δ ≠ 0) (hcBar : 0 < cBar) (hc : 0 < c) (h : ℝ → ℝ) :
    contactStationaryLHS μTilde nuTildeSq δ cBar h c = 0 ↔
      deriv (fun x ↦ x ^ (2 + δ) * h x) c =
        -((μTilde / nuTildeSq) / δ) * (1 / c - cBar ^ δ / c ^ (1 + δ)) * (c ^ (2 + δ) * h c) := by
  rw [contactStationaryLHS_def]
  have hcoeff : (1 - (cBar / c) ^ δ) * c ^ (1 + δ) =
      (1 / c - cBar ^ δ / c ^ (1 + δ)) * c ^ (2 + δ) := by
    rw [Real.div_rpow hcBar.le hc.le]
    have hc_pow : c ^ (2 + δ) = c * c ^ (1 + δ) := by
      rw [show 2 + δ = 1 + (1 + δ) by ring, Real.rpow_add hc, Real.rpow_one]
    have hcδ : c ^ (1 + δ) = c * c ^ δ := by rw [Real.rpow_add hc, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hc _).ne', hc.ne']
    rw [hc_pow, hcδ]; ring
  have hterm : (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c =
      (nuTildeSq / 2) * (((μTilde / nuTildeSq) / δ) * (1 / c - cBar ^ δ / c ^ (1 + δ)) *
        (c ^ (2 + δ) * h c)) := by
    calc (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c
        = (μTilde / (2 * δ)) * ((1 - (cBar / c) ^ δ) * c ^ (1 + δ)) * h c := by ring
      _ = (μTilde / (2 * δ)) * ((1 / c - cBar ^ δ / c ^ (1 + δ)) * c ^ (2 + δ)) * h c := by
          rw [hcoeff]
      _ = _ := by field_simp [hnu, hδ]
  rw [hterm, ← mul_add]
  have hnu2 : nuTildeSq / 2 ≠ 0 := div_ne_zero hnu two_ne_zero
  constructor <;> intro h0
  · have hsum := (mul_eq_zero.mp h0).resolve_left hnu2
    linarith
  · rw [h0]; ring

private lemma hasDerivAt_amoroso_prod {hBar cBar δ γ c : ℝ} (hδ : δ ≠ 0) (hcBar : 0 < cBar)
    (hc : 0 < c) :
    HasDerivAt (fun x ↦ x ^ (2 + δ) * amorosoProfile hBar cBar δ γ x)
      (-(γ / δ) * (1 / c - cBar ^ δ / c ^ (1 + δ)) *
        (c ^ (2 + δ) * amorosoProfile hBar cBar δ γ c)) c := by
  have heq : (fun x ↦ x ^ (2 + δ) * amorosoProfile hBar cBar δ γ x) =ᶠ[𝓝 c]
      fun x ↦ (hBar * cBar ^ (2 + δ + γ / δ) * Real.exp (γ / δ ^ 2)) *
        (x ^ (-(γ / δ)) * Real.exp (-(γ / δ ^ 2) * cBar ^ δ * x ^ (-δ))) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    rw [amorosoProfile_def, Real.div_rpow hcBar.le hx.le, Real.div_rpow hcBar.le hx.le]
    have hxpow : x ^ (2 + δ) / x ^ (2 + δ + γ / δ) = x ^ (-(γ / δ)) := by
      rw [← Real.rpow_sub hx]; congr 1; ring
    have hxneg : (x ^ δ)⁻¹ = x ^ (-δ) := (Real.rpow_neg hx.le δ).symm
    calc x ^ (2 + δ) * (hBar * (cBar ^ (2 + δ + γ / δ) / x ^ (2 + δ + γ / δ)) *
          Real.exp (-(γ / δ ^ 2) * (cBar ^ δ / x ^ δ - 1)))
        = hBar * cBar ^ (2 + δ + γ / δ) * (x ^ (2 + δ) / x ^ (2 + δ + γ / δ)) *
            Real.exp (-(γ / δ ^ 2) * cBar ^ δ * (x ^ δ)⁻¹ + γ / δ ^ 2) := by ring_nf
      _ = _ := by rw [hxpow, hxneg, Real.exp_add]; ring
  have h1 : HasDerivAt (fun x ↦ x ^ (-(γ / δ))) (-(γ / δ) * c ^ (-(γ / δ) - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  have h2 : HasDerivAt (fun x ↦ Real.exp (-(γ / δ ^ 2) * cBar ^ δ * x ^ (-δ)))
      (Real.exp (-(γ / δ ^ 2) * cBar ^ δ * c ^ (-δ)) *
        (-(γ / δ ^ 2) * cBar ^ δ * (-δ * c ^ (-δ - 1)))) c :=
    ((Real.hasDerivAt_rpow_const (Or.inl hc.ne')).const_mul (-(γ / δ ^ 2) * cBar ^ δ)).exp
  refine (((h1.mul h2).const_mul (hBar * cBar ^ (2 + δ + γ / δ) * Real.exp (γ / δ ^ 2)))
    |>.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [heq.eq_of_nhds]
  have hr1 : c ^ (-(γ / δ) - 1) = c ^ (-(γ / δ)) * c⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc, sub_eq_add_neg]
  have hr2 : c ^ (-δ - 1) = (c ^ (1 + δ))⁻¹ := by
    rw [show -δ - 1 = -(1 + δ) by ring, Real.rpow_neg hc.le]
  rw [hr1, hr2]
  field_simp [hc.ne', hδ, (Real.rpow_pos_of_pos hc (1 + δ)).ne']
  ring

/-- The Amoroso profile satisfies the first-order stationary flux equation
`contactStationaryLHS = 0` on $(0, \infty)$ for $\gamma = \tilde\mu / \tilde\nu^2$. -/
theorem contactStationaryLHS_amorosoProfile {μTilde nuTildeSq δ cBar hBar c : ℝ}
    (hnu : nuTildeSq ≠ 0) (hδ : δ ≠ 0) (hcBar : 0 < cBar) (hc : 0 < c) :
    contactStationaryLHS μTilde nuTildeSq δ cBar
      (amorosoProfile hBar cBar δ (μTilde / nuTildeSq)) c = 0 := by
  rw [contactStationaryLHS_iff_ode hnu hδ hcBar hc]
  exact (hasDerivAt_amoroso_prod hδ hcBar hc).deriv

/-- The Amoroso profile is a stationary solution of the strong contact Fokker–Planck operator
`contactFokkerPlanckStrongRHS = 0` on $(0, \infty)$. -/
theorem contactFokkerPlanckStrongRHS_amorosoProfile {μTilde nuTildeSq δ cBar hBar c : ℝ}
    (hnu : nuTildeSq ≠ 0) (hδ : δ ≠ 0) (hcBar : 0 < cBar) (hc : 0 < c) :
    contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar
      (amorosoProfile hBar cBar δ (μTilde / nuTildeSq)) c = 0 := by
  have hev : deriv (fun x ↦ x ^ (2 + δ) *
      amorosoProfile hBar cBar δ (μTilde / nuTildeSq) x) =ᶠ[𝓝 c]
      fun x ↦ -((μTilde / nuTildeSq) / δ) *
        ((1 - (cBar / x) ^ δ) * x ^ (1 + δ) *
          amorosoProfile hBar cBar δ (μTilde / nuTildeSq) x) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    have hstat :=
      contactStationaryLHS_amorosoProfile (μTilde := μTilde) (hBar := hBar) hnu hδ hcBar hx
    rw [contactStationaryLHS_def] at hstat
    have hnu2 : nuTildeSq / 2 ≠ 0 := div_ne_zero hnu two_ne_zero
    have hdiv : deriv (fun y ↦ y ^ (2 + δ) *
          amorosoProfile hBar cBar δ (μTilde / nuTildeSq) y) x =
        (-((μTilde / (2 * δ)) * (1 - (cBar / x) ^ δ) * x ^ (1 + δ) *
          amorosoProfile hBar cBar δ (μTilde / nuTildeSq) x)) / (nuTildeSq / 2) := by
      rw [eq_div_iff hnu2, mul_comm]; exact eq_neg_of_add_eq_zero_left hstat
    rw [hdiv]; field_simp [hnu, hδ]
  rw [contactFokkerPlanckStrongRHS_def, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_const_mul_field]
  field_simp [hnu, hδ]; ring

/-- Global uniqueness of the stationary Amoroso solution on $(0, \infty)$: any $C^1$ solution $h$
of `contactStationaryLHS = 0` on $(0, \infty)$ satisfies
$h(c) = \mathrm{amorosoProfile}(h(\bar c), \bar c, \delta, \tilde\mu / \tilde\nu^2, c)$. -/
theorem eq_amorosoProfile_of_contactStationaryLHS_eq_zero {μTilde nuTildeSq δ cBar : ℝ}
    (hnu : nuTildeSq ≠ 0) (hδ : δ ≠ 0) (hcBar : 0 < cBar) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Ioi 0))
    (hstat : ∀ c ∈ Ioi (0 : ℝ), contactStationaryLHS μTilde nuTildeSq δ cBar h c = 0)
    {c : ℝ} (hc : 0 < c) :
    h c = amorosoProfile (h cBar) cBar δ (μTilde / nuTildeSq) c := by
  let γ : ℝ := μTilde / nuTildeSq
  let F : ℝ → ℝ := fun x ↦
    (x ^ (2 + δ) * h x) * (x ^ (γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / x) ^ δ - 1)))
  have hderiv_zero : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F 0 x := fun x hx ↦ by
    have hx_d : HasDerivAt h (deriv h x) x :=
      ((hh.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
    have hρ_d : HasDerivAt (fun y : ℝ ↦ y ^ (2 + δ) * h y)
        (-((μTilde / nuTildeSq) / δ) * (1 / x - cBar ^ δ / x ^ (1 + δ)) * (x ^ (2 + δ) * h x))
        x := by
      have hp := (Real.hasDerivAt_rpow_const (p := 2 + δ) (Or.inl hx.ne')).mul hx_d
      exact hp.congr_deriv (by
        rw [← hp.deriv]; exact (contactStationaryLHS_iff_ode hnu hδ hcBar hx h).mp (hstat x hx))
    have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ (γ / δ)) ((γ / δ) * x ^ (γ / δ - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hcdiv_d : HasDerivAt (fun y : ℝ ↦ cBar / y) (-(cBar / x ^ 2)) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul cBar
    have hcrpow_d : HasDerivAt (fun y : ℝ ↦ (cBar / y) ^ δ)
        (δ * (cBar / x) ^ (δ - 1) * (-(cBar / x ^ 2))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (div_pos hcBar hx).ne')).comp x hcdiv_d
    have hexp_d := ((hcrpow_d.sub_const 1).const_mul (γ / δ ^ 2)).exp
    refine (hρ_d.mul (hpow2.mul hexp_d)).congr_deriv ?_
    change -(γ / δ) * (1 / x - cBar ^ δ / x ^ (1 + δ)) * (x ^ (2 + δ) * h x) *
        (x ^ (γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / x) ^ δ - 1))) +
      (x ^ (2 + δ) * h x) *
        (((γ / δ) * x ^ (γ / δ - 1)) * Real.exp ((γ / δ ^ 2) * ((cBar / x) ^ δ - 1)) +
          x ^ (γ / δ) * (Real.exp ((γ / δ ^ 2) * ((cBar / x) ^ δ - 1)) *
            ((γ / δ ^ 2) * (δ * (cBar / x) ^ (δ - 1) * -(cBar / x ^ 2))))) = 0
    have hp1 : x ^ (γ / δ - 1) = x ^ (γ / δ) * x⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx, sub_eq_add_neg]
    have hp2 : (cBar / x) ^ (δ - 1) * (cBar / x ^ 2) = cBar ^ δ / x ^ (1 + δ) := by
      rw [Real.div_rpow hcBar.le hx.le]
      have hc1 : cBar ^ (δ - 1) * cBar = cBar ^ δ := by
        nth_rw 2 [← Real.rpow_one cBar]; rw [← Real.rpow_add hcBar]; congr 1; ring
      have hx1 : x ^ (δ - 1) * x ^ 2 = x ^ (1 + δ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; push_cast; ring
      field_simp [hx.ne', (Real.rpow_pos_of_pos hx _).ne']
      rw [hc1, hx1]; ring
    rw [hp1]
    have hmul_eq : δ * (cBar / x) ^ (δ - 1) * -(cBar / x ^ 2) =
        -δ * ((cBar / x) ^ (δ - 1) * (cBar / x ^ 2)) := by ring
    rw [hmul_eq, hp2]
    field_simp [hx.ne', hδ, (Real.rpow_pos_of_pos hx (1 + δ)).ne']
    ring
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (hderiv_zero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv_zero x hx).deriv) hc hcBar
  dsimp only [F] at hconst
  rw [div_self hcBar.ne', Real.one_rpow, sub_self, mul_zero, Real.exp_zero, mul_one] at hconst
  have hc_comb : (c ^ (2 + δ) * h c) *
      (c ^ (γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / c) ^ δ - 1))) =
      h c * (c ^ (2 + δ + γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / c) ^ δ - 1))) := by
    have : c ^ (2 + δ + γ / δ) = c ^ (2 + δ) * c ^ (γ / δ) := Real.rpow_add hc _ _
    rw [this]; ring
  have hcBar_comb : (cBar ^ (2 + δ) * h cBar) * cBar ^ (γ / δ) =
      h cBar * cBar ^ (2 + δ + γ / δ) := by
    have : cBar ^ (2 + δ + γ / δ) = cBar ^ (2 + δ) * cBar ^ (γ / δ) := Real.rpow_add hcBar _ _
    rw [this]; ring
  rw [hc_comb, hcBar_comb] at hconst
  rw [amorosoProfile_def, Real.div_rpow hcBar.le hc.le]
  change h c = h cBar * (cBar ^ (2 + δ + γ / δ) / c ^ (2 + δ + γ / δ)) *
    Real.exp (-(γ / δ ^ 2) * ((cBar / c) ^ δ - 1))
  rw [show -(γ / δ ^ 2) * ((cBar / c) ^ δ - 1) = -(γ / δ ^ 2 * ((cBar / c) ^ δ - 1)) by ring,
    Real.exp_neg]
  have hpos_pow : 0 < c ^ (2 + δ + γ / δ) := Real.rpow_pos_of_pos hc _
  have hpos_exp : 0 < Real.exp ((γ / δ ^ 2) * ((cBar / c) ^ δ - 1)) := Real.exp_pos _
  calc h c
      = (h c * (c ^ (2 + δ + γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / c) ^ δ - 1)))) /
          (c ^ (2 + δ + γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / c) ^ δ - 1))) := by
        field_simp [hpos_pow.ne', hpos_exp.ne']
    _ = (h cBar * cBar ^ (2 + δ + γ / δ)) /
          (c ^ (2 + δ + γ / δ) * Real.exp ((γ / δ ^ 2) * ((cBar / c) ^ δ - 1))) := by rw [hconst]
    _ = _ := by field_simp [hpos_pow.ne', hpos_exp.ne']

/-- Canonical `TauCeti.Probability` generalized-gamma representation of the normalized Amoroso
contact equilibrium density ($\delta > 0$, $\gamma > 0$). -/
theorem amorosoProfile_eq_generalizedGammaPDFReal {cBar δ γ c : ℝ} (hcBar : 0 < cBar)
    (hδ : 0 < δ) (hγ : 0 < γ) (hc : 0 < c) :
    amorosoProfile
      (δ * (γ / δ ^ 2) ^ ((1 + δ + γ / δ) / δ) / (cBar * Real.Gamma ((1 + δ + γ / δ) / δ)) *
        Real.exp (-(γ / δ ^ 2)))
      cBar δ γ c =
      TauCeti.Probability.generalizedGammaPDFReal ((1 + δ + γ / δ) / δ) (-δ)
        ((γ / δ ^ 2) ^ (1 / δ) * cBar) c := by
  have ha : 0 < (1 + δ + γ / δ) / δ := by positivity
  have hs : 0 < (γ / δ ^ 2) ^ (1 / δ) * cBar := by positivity
  rw [amorosoProfile_def,
    TauCeti.Probability.generalizedGammaPDFReal_of_pos ha (neg_ne_zero.mpr hδ.ne') hs hc,
    abs_neg, abs_of_pos hδ]
  have hpow_neg : ((c / ((γ / δ ^ 2) ^ (1 / δ) * cBar)) ^ (-δ)) =
      (γ / δ ^ 2) * (cBar / c) ^ δ := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      Real.div_rpow (by positivity) hc.le, Real.mul_rpow (by positivity) hcBar.le,
      ← Real.rpow_mul (by positivity), show (1 / δ) * δ = 1 by field_simp, Real.rpow_one,
      mul_div_assoc, Real.div_rpow hcBar.le hc.le]
  have hpow_a : (c / ((γ / δ ^ 2) ^ (1 / δ) * cBar)) ^ (((1 + δ + γ / δ) / δ) * (-δ) - 1) =
      (γ / δ ^ 2) ^ ((2 + δ + γ / δ) / δ) * (cBar / c) ^ (2 + δ + γ / δ) := by
    have hexp : ((1 + δ + γ / δ) / δ) * (-δ) - 1 = -(2 + δ + γ / δ) := by field_simp; ring
    rw [hexp, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      Real.div_rpow (by positivity) hc.le, Real.mul_rpow (by positivity) hcBar.le,
      ← Real.rpow_mul (by positivity),
      show (1 / δ) * (2 + δ + γ / δ) = (2 + δ + γ / δ) / δ by ring,
      mul_div_assoc, Real.div_rpow hcBar.le hc.le]
  have hnorm' : (γ / δ ^ 2) ^ ((1 + δ + γ / δ) / δ) =
      (γ / δ ^ 2) ^ ((2 + δ + γ / δ) / δ) / (γ / δ ^ 2) ^ (1 / δ) := by
    rw [← Real.rpow_sub (by positivity)]; congr 1; ring
  have hexp_eq : Real.exp (-(γ / δ ^ 2)) * Real.exp (-(γ / δ ^ 2) * ((cBar / c) ^ δ - 1)) =
      Real.exp (-((γ / δ ^ 2) * (cBar / c) ^ δ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hpow_neg, hpow_a, hnorm']
  calc δ * ((γ / δ ^ 2) ^ ((2 + δ + γ / δ) / δ) / (γ / δ ^ 2) ^ (1 / δ)) /
        (cBar * Real.Gamma ((1 + δ + γ / δ) / δ)) * Real.exp (-(γ / δ ^ 2)) *
        (cBar / c) ^ (2 + δ + γ / δ) * Real.exp (-(γ / δ ^ 2) * ((cBar / c) ^ δ - 1))
      = δ / ((γ / δ ^ 2) ^ (1 / δ) * cBar * Real.Gamma ((1 + δ + γ / δ) / δ)) *
          ((γ / δ ^ 2) ^ ((2 + δ + γ / δ) / δ) * (cBar / c) ^ (2 + δ + γ / δ)) *
          (Real.exp (-(γ / δ ^ 2)) * Real.exp (-(γ / δ ^ 2) * ((cBar / c) ^ δ - 1))) := by
        field_simp [hcBar.ne', (Real.Gamma_pos_of_pos ha).ne',
          (Real.rpow_pos_of_pos (by positivity : 0 < γ / δ ^ 2) (1 / δ)).ne']
    _ = _ := by rw [hexp_eq]

/-- Unit-mass normalization $\int_0^\infty h_\infty(c)\,\mathrm{d}c = 1$ of the Amoroso
equilibrium density via `TauCeti.Probability.generalizedGammaMeasure`. -/
theorem integral_amorosoProfile_Ioi_eq_one {cBar δ γ : ℝ} (hcBar : 0 < cBar)
    (hδ : 0 < δ) (hγ : 0 < γ) :
    ∫ c in Ioi (0 : ℝ),
      amorosoProfile
        (δ * (γ / δ ^ 2) ^ ((1 + δ + γ / δ) / δ) / (cBar * Real.Gamma ((1 + δ + γ / δ) / δ)) *
          Real.exp (-(γ / δ ^ 2)))
        cBar δ γ c = 1 := by
  let a : ℝ := (1 + δ + γ / δ) / δ
  let s : ℝ := (γ / δ ^ 2) ^ (1 / δ) * cBar
  have ha : 0 < a := by positivity
  have hs : 0 < s := by positivity
  have hprob := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure
    ha (neg_ne_zero.mpr hδ.ne') hs
  have huniv : (TauCeti.Probability.generalizedGammaMeasure a (-δ) s) univ = 1 :=
    hprob.measure_univ
  rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have heq : EqOn
      (amorosoProfile
        (δ * (γ / δ ^ 2) ^ ((1 + δ + γ / δ) / δ) / (cBar * Real.Gamma ((1 + δ + γ / δ) / δ)) *
          Real.exp (-(γ / δ ^ 2)))
        cBar δ γ)
      (TauCeti.Probability.generalizedGammaPDFReal a (-δ) s) (Ioi 0) :=
    fun c hc ↦ amorosoProfile_eq_generalizedGammaPDFReal hcBar hδ hγ hc
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hind : (Ioi (0 : ℝ)).indicator (TauCeti.Probability.generalizedGammaPDFReal a (-δ) s) =
      TauCeti.Probability.generalizedGammaPDFReal a (-δ) s := by
    ext c; by_cases hc : c ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hc _
    · rw [indicator_of_notMem hc,
        TauCeti.Probability.generalizedGammaPDFReal_of_nonpos (not_lt.mp hc)]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (TauCeti.Probability.generalizedGammaPDFReal_nonneg a (-δ) s))
    (TauCeti.Probability.measurable_generalizedGammaPDFReal a (-δ) s).aestronglyMeasurable]
  simp_rw [← TauCeti.Probability.generalizedGammaPDF_eq_ofReal]
  rw [huniv, ENNReal.toReal_one]

/-- At $\delta = 1$, the normalized Amoroso equilibrium specializes to
`TauCeti.Probability.inverseGammaPDFReal (2 + γ) (γ * cBar) c`. -/
theorem amorosoProfile_one_eq_inverseGammaPDFReal {cBar γ c : ℝ} (hcBar : 0 < cBar)
    (hγ : 0 < γ) (hc : 0 < c) :
    amorosoProfile (γ ^ (2 + γ) / (cBar * Real.Gamma (2 + γ)) * Real.exp (-γ)) cBar 1 γ c =
      TauCeti.Probability.inverseGammaPDFReal (2 + γ) (γ * cBar) c := by
  have ha : 0 < 2 + γ := by linarith
  rw [amorosoProfile_def,
    TauCeti.Probability.inverseGammaPDFReal_of_pos ha (mul_pos hγ hcBar) hc,
    show 2 + (1 : ℝ) + γ / 1 = 3 + γ by ring, show (1 : ℝ) ^ 2 = 1 by norm_num, div_one,
    Real.rpow_one, Real.div_rpow hcBar.le hc.le,
    show cBar ^ (3 + γ) / c ^ (3 + γ) = cBar * cBar ^ (2 + γ) * c ^ (-(2 + γ) - 1) by
      rw [show (3 + γ : ℝ) = 1 + (2 + γ) by ring, Real.rpow_add hcBar, Real.rpow_one,
        show -(2 + γ) - 1 = -(1 + (2 + γ)) by ring, Real.rpow_neg hc.le, div_eq_mul_inv],
    Real.mul_rpow hγ.le hcBar.le]
  have hexp : Real.exp (-γ) * Real.exp (-γ * (cBar / c - 1)) = Real.exp (-(γ * cBar) / c) := by
    rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
  calc γ ^ (2 + γ) / (cBar * Real.Gamma (2 + γ)) * Real.exp (-γ) *
        (cBar * cBar ^ (2 + γ) * c ^ (-(2 + γ) - 1)) * Real.exp (-γ * (cBar / c - 1))
      = γ ^ (2 + γ) * cBar ^ (2 + γ) / Real.Gamma (2 + γ) * c ^ (-(2 + γ) - 1) *
          (Real.exp (-γ) * Real.exp (-γ * (cBar / c - 1))) := by
        field_simp [hcBar.ne', (Real.Gamma_pos_of_pos ha).ne']
    _ = _ := by rw [hexp]

/-- Weak-to-strong Fokker–Planck integration by parts for the degenerate $\delta = 0$ contact
model on compactly supported $C^2$ observables $\varphi \in C_c^2((0, \infty))$. -/
theorem contactDegenerateWeakRHS_eq_strong {μTilde nuTildeSq cBar : ℝ} (hcBar : 0 < cBar)
    {h φ : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Ioi 0)) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi (0 : ℝ)) :
    contactDegenerateWeakRHS μTilde nuTildeSq cBar h φ =
      ∫ c in Ioi (0 : ℝ), φ c * contactDegenerateStrongRHS μTilde nuTildeSq cBar h c := by
  have hcdiv_ne : ∀ x ∈ Ioi (0 : ℝ), x / cBar ≠ (0 : ℝ) := fun _ hx ↦ div_ne_zero hx.ne' hcBar.ne'
  have hw₁ : ContDiffOn ℝ 1 (fun x : ℝ ↦ x * Real.log (x / cBar) * h x) (Ioi 0) :=
    (contDiffOn_id.mul ((contDiffOn_id.div_const cBar).log hcdiv_ne)).mul (hh.of_le (by norm_num))
  have hw₂ : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2 * h x) (Ioi 0) := (contDiffOn_id.pow 2).mul hh
  rw [contactDegenerateWeakRHS_def]
  have hlhs : (fun c ↦ (-deriv φ c * (μTilde / 2) * Real.log (c / cBar) * c +
        (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ 2) * h c) =
      fun c ↦ -(μTilde / 2) * (deriv φ c * (c * Real.log (c / cBar) * h c)) +
        (nuTildeSq / 2) * (iteratedDeriv 2 φ c * (c ^ 2 * h c)) := by ext c; ring
  have hrhs : (fun c ↦ φ c * contactDegenerateStrongRHS μTilde nuTildeSq cBar h c) =
      fun c ↦ φ c * ((μTilde / 2) * deriv (fun x ↦ x * Real.log (x / cBar) * h x) c +
        (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ 2 * h x) c) := by
    ext c; rw [contactDegenerateStrongRHS_def]
  rw [hlhs, hrhs]
  exact weakToStrong_ibp (μTilde / 2) (nuTildeSq / 2) hw₁ hw₂ hφ hsupp ht

/-- General weak-to-strong Fokker–Planck integration by parts for the degenerate $\delta = 0$
social-contact model on arbitrary $C^2((0, \infty))$ observables $\varphi$ (not necessarily
compactly supported) under zero-flux and vanishing diffusive boundary conditions at $c \to 0^+$ and
$c \to \infty$ (`arxiv_v2.tex`, Eqs. (2.20)–(2.21), lines 294–301). -/
theorem contactDegenerateWeakRHS_eq_strong_of_zeroFlux {μTilde nuTildeSq cBar : ℝ}
    (hcBar : 0 < cBar) {h φ : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Ioi 0))
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hIntW : IntegrableOn (fun c ↦ (-deriv φ c * (μTilde / 2) * Real.log (c / cBar) * c +
      (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ 2) * h c) (Ioi 0))
    (hIntS : IntegrableOn (fun c ↦
      φ c * contactDegenerateStrongRHS μTilde nuTildeSq cBar h c) (Ioi 0))
    (hFlux0 : Tendsto (fun c ↦ φ c * ((nuTildeSq / 2) * deriv (fun x ↦ x ^ 2 * h x) c +
      (μTilde / 2) * c * Real.log (c / cBar) * h c)) (𝓝[>] 0) (𝓝 0))
    (hFluxTop : Tendsto (fun c ↦ φ c * ((nuTildeSq / 2) * deriv (fun x ↦ x ^ 2 * h x) c +
      (μTilde / 2) * c * Real.log (c / cBar) * h c)) atTop (𝓝 0))
    (hDiff0 : Tendsto (fun c ↦ deriv φ c * (c ^ 2 * h c)) (𝓝[>] 0) (𝓝 0))
    (hDiffTop : Tendsto (fun c ↦ deriv φ c * (c ^ 2 * h c)) atTop (𝓝 0)) :
    contactDegenerateWeakRHS μTilde nuTildeSq cBar h φ =
      ∫ c in Ioi (0 : ℝ), φ c * contactDegenerateStrongRHS μTilde nuTildeSq cBar h c := by
  have hcdiv_ne : ∀ x ∈ Ioi (0 : ℝ), x / cBar ≠ (0 : ℝ) := fun _ hx ↦ div_ne_zero hx.ne' hcBar.ne'
  have hw₁ : ContDiffOn ℝ 1 (fun x : ℝ ↦ x * Real.log (x / cBar) * h x) (Ioi 0) :=
    (contDiffOn_id.mul ((contDiffOn_id.div_const cBar).log hcdiv_ne)).mul (hh.of_le (by norm_num))
  have hw₂ : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2 * h x) (Ioi 0) := (contDiffOn_id.pow 2).mul hh
  rw [contactDegenerateWeakRHS_def]
  have hlhs : (fun c ↦ (-deriv φ c * (μTilde / 2) * Real.log (c / cBar) * c +
        (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ 2) * h c) =
      fun c ↦ -(μTilde / 2) * (deriv φ c * (c * Real.log (c / cBar) * h c)) +
        (nuTildeSq / 2) * (iteratedDeriv 2 φ c * (c ^ 2 * h c)) := by ext c; ring
  have hrhs : (fun c ↦ φ c * contactDegenerateStrongRHS μTilde nuTildeSq cBar h c) =
      fun c ↦ φ c * ((μTilde / 2) * deriv (fun x ↦ x * Real.log (x / cBar) * h x) c +
        (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ 2 * h x) c) := by
    ext c; rw [contactDegenerateStrongRHS_def]
  have hflux_eq : (fun c ↦ φ c * ((μTilde / 2) * (c * Real.log (c / cBar) * h c) +
        (nuTildeSq / 2) * deriv (fun x ↦ x ^ 2 * h x) c)) =
      fun c ↦ φ c * ((nuTildeSq / 2) * deriv (fun x ↦ x ^ 2 * h x) c +
        (μTilde / 2) * c * Real.log (c / cBar) * h c) := by
    ext c; ring
  rw [hlhs, hrhs]
  rw [hlhs] at hIntW
  rw [hrhs] at hIntS
  rw [← hflux_eq] at hFlux0 hFluxTop
  exact weakToStrong_ibp_of_zeroFlux (μTilde / 2) (nuTildeSq / 2) hw₁ hw₂ hφ
    hIntW hIntS hFlux0 hFluxTop hDiff0 hDiffTop

/-- Explicit log-normal density formula on $c > 0$. -/
theorem logNormalContactDensity_of_pos (cBar : ℝ) (σ : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    logNormalContactDensity cBar σ c =
      (c * √(2 * Real.pi * (σ : ℝ)))⁻¹ *
        Real.exp (-(Real.log c - (Real.log cBar - (σ : ℝ))) ^ 2 / (2 * (σ : ℝ))) := by
  rw [logNormalContactDensity_def, TauCeti.Probability.logNormalPDFReal_of_pos hc]

/-- The log-normal contact density solves the degenerate ($\delta = 0$) first-order stationary
flux ODE on $(0, \infty)$ when $\tilde\mu \sigma = \tilde\nu^2$. -/
theorem logNormalContactDensity_stationaryODE {μTilde nuTildeSq cBar : ℝ} {σ : ℝ≥0}
    (hcBar : 0 < cBar) (hσ : σ ≠ 0) (hbal : μTilde * (σ : ℝ) = nuTildeSq) {c : ℝ} (hc : 0 < c) :
    (nuTildeSq / 2) * deriv (fun x ↦ x ^ 2 * logNormalContactDensity cBar σ x) c +
      (μTilde / 2) * c * Real.log (c / cBar) * logNormalContactDensity cBar σ c = 0 := by
  have hσ_pos : 0 < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  set m : ℝ := Real.log cBar - (σ : ℝ)
  set C : ℝ := (√(2 * Real.pi * (σ : ℝ)))⁻¹
  have heq : (fun x ↦ x ^ 2 * logNormalContactDensity cBar σ x) =ᶠ[𝓝 c]
      fun x ↦ C * (x * Real.exp (-(Real.log x - m) ^ 2 / (2 * (σ : ℝ)))) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    rw [logNormalContactDensity_of_pos cBar σ hx]
    dsimp [C, m]; rw [mul_inv]; field_simp [hx.ne']
  have hlog := (Real.hasDerivAt_log hc.ne').sub_const m
  have hsq : HasDerivAt (fun x ↦ (Real.log x - m) ^ 2)
      (c⁻¹ * (Real.log c - m) + (Real.log c - m) * c⁻¹) c := by
    simpa only [sq, Pi.mul_def] using hlog.mul hlog
  have harg : HasDerivAt (fun x ↦ -(Real.log x - m) ^ 2 / (2 * (σ : ℝ)))
      (-(Real.log c - m) / ((σ : ℝ) * c)) c :=
    (hsq.neg.div_const (2 * (σ : ℝ))).congr_deriv (by field_simp [hσ_pos.ne', hc.ne']; ring)
  have hd := (((hasDerivAt_id c).mul harg.exp).const_mul C).congr_of_eventuallyEq heq
  rw [hd.deriv, logNormalContactDensity_of_pos cBar σ hc, Real.log_div hc.ne' hcBar.ne']
  dsimp [C, m]; rw [mul_inv, ← hbal]; field_simp [hσ_pos.ne', hc.ne']; ring

/-- The log-normal contact density is a stationary solution of the degenerate ($\delta = 0$)
strong Fokker–Planck operator `contactDegenerateStrongRHS = 0` on $(0, \infty)$. -/
theorem contactDegenerateStrongRHS_logNormalContactDensity {μTilde nuTildeSq cBar : ℝ} {σ : ℝ≥0}
    (hcBar : 0 < cBar) (hσ : σ ≠ 0) (hbal : μTilde * (σ : ℝ) = nuTildeSq) {c : ℝ} (hc : 0 < c) :
    contactDegenerateStrongRHS μTilde nuTildeSq cBar (logNormalContactDensity cBar σ) c = 0 := by
  have hσ_pos : 0 < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hev : deriv (fun u ↦ u ^ 2 * logNormalContactDensity cBar σ u) =ᶠ[𝓝 c]
      fun x ↦ -((σ : ℝ)⁻¹) * (x * Real.log (x / cBar) * logNormalContactDensity cBar σ x) := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    have hs1 := logNormalContactDensity_stationaryODE (μTilde := 1) (nuTildeSq := (σ : ℝ))
      hcBar hσ (one_mul _) hx
    have hσ2 : (σ : ℝ) / 2 ≠ 0 := div_ne_zero hσ_pos.ne' two_ne_zero
    have hdiv : deriv (fun y ↦ y ^ 2 * logNormalContactDensity cBar σ y) x =
        (-((1 / 2 : ℝ) * x * Real.log (x / cBar) * logNormalContactDensity cBar σ x)) /
          ((σ : ℝ) / 2) := by
      rw [eq_div_iff hσ2, mul_comm]; exact eq_neg_of_add_eq_zero_left hs1
    rw [hdiv]; field_simp [hσ_pos.ne']
  rw [contactDegenerateStrongRHS_def, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_const_mul_field, ← hbal]
  field_simp [hσ_pos.ne']; ring

/-- Integrability of the stationary log-normal contact density on $(0, \infty)$. -/
theorem integrableOn_logNormalContactDensity (cBar : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    IntegrableOn (logNormalContactDensity cBar σ) (Ioi (0 : ℝ)) volume := by
  set m : ℝ := Real.log cBar - (σ : ℝ)
  have huniv : (TauCeti.Probability.logNormalMeasure m σ) univ = 1 := measure_univ
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hσ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have heq : logNormalContactDensity cBar σ = TauCeti.Probability.logNormalPDFReal m σ := by
    ext c; exact logNormalContactDensity_def cBar σ c
  have hint : Integrable (logNormalContactDensity cBar σ) volume := by
    rw [heq]
    refine ⟨(TauCeti.Probability.measurable_logNormalPDFReal m σ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ c, ‖TauCeti.Probability.logNormalPDFReal m σ c‖ₑ =
        TauCeti.Probability.logNormalPDF m σ c := fun c ↦ by
      rw [TauCeti.Probability.logNormalPDF_eq_ofReal,
        Real.eNorm_eq_ofReal (TauCeti.Probability.logNormalPDFReal_nonneg m σ c)]
    simp_rw [hnorm]; rw [huniv]; exact ENNReal.one_lt_top
  exact hint.integrableOn

/-- Unit total mass $\int_0^\infty h_\infty(c)\,\mathrm{d}c = 1$ of the stationary log-normal
contact density. -/
theorem integral_logNormalContactDensity_Ioi_eq_one (cBar : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∫ c in Ioi (0 : ℝ), logNormalContactDensity cBar σ c = 1 := by
  set m : ℝ := Real.log cBar - (σ : ℝ)
  have huniv : (TauCeti.Probability.logNormalMeasure m σ) univ = 1 := measure_univ
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hσ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have heq : logNormalContactDensity cBar σ = TauCeti.Probability.logNormalPDFReal m σ := by
    ext c; exact logNormalContactDensity_def cBar σ c
  have hind : (Ioi (0 : ℝ)).indicator (logNormalContactDensity cBar σ) =
      logNormalContactDensity cBar σ := by
    ext c; by_cases hc : c ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hc _
    · rw [indicator_of_notMem hc, logNormalContactDensity_def,
        TauCeti.Probability.logNormalPDFReal_of_nonpos (not_lt.mp hc)]
  rw [← integral_indicator measurableSet_Ioi, hind, heq, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (TauCeti.Probability.logNormalPDFReal_nonneg m σ))
    (TauCeti.Probability.measurable_logNormalPDFReal m σ).aestronglyMeasurable]
  simp_rw [← TauCeti.Probability.logNormalPDF_eq_ofReal]; rw [huniv, ENNReal.toReal_one]

/-- Exact mean of the stationary log-normal contact measure:
$\mathbb{E}[c] = \bar c e^{-\sigma/2}$. -/
theorem integral_id_logNormalContactMeasure {cBar : ℝ} (hcBar : 0 < cBar) (σ : ℝ≥0) :
    ∫ c, c ∂logNormalContactMeasure cBar σ = cBar * Real.exp (-(σ : ℝ) / 2) := by
  rw [logNormalContactMeasure_def, TauCeti.Probability.integral_id_logNormalMeasure,
    show Real.log cBar - (σ : ℝ) + (σ : ℝ) / 2 = Real.log cBar + (-(σ : ℝ) / 2) by ring,
    Real.exp_add, Real.exp_log hcBar]

/-- Exact variance of the stationary log-normal contact measure:
$\mathrm{Var}(c) = \bar c^2 (1 - e^{-\sigma})$. -/
theorem variance_id_logNormalContactMeasure {cBar : ℝ} (hcBar : 0 < cBar) (σ : ℝ≥0) :
    variance id (logNormalContactMeasure cBar σ) = cBar ^ 2 * (1 - Real.exp (-(σ : ℝ))) := by
  rw [logNormalContactMeasure_def, TauCeti.Probability.variance_id_logNormalMeasure,
    show 2 * (Real.log cBar - (σ : ℝ)) + (σ : ℝ) = (2 : ℕ) * Real.log cBar + -(σ : ℝ) by ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log hcBar]
  calc (Real.exp (σ : ℝ) - 1) * (cBar ^ 2 * Real.exp (-(σ : ℝ)))
      = cBar ^ 2 * (Real.exp (σ : ℝ) * Real.exp (-(σ : ℝ)) - Real.exp (-(σ : ℝ))) := by ring
    _ = cBar ^ 2 * (1 - Real.exp (-(σ : ℝ))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Non-compactly-supported observable witness: applying
`contactDegenerateWeakRHS_eq_strong_of_zeroFlux` to the unbounded identity observable
$\varphi(c) = c$ and the stationary log-normal density $h_\infty$ gives
$\mathrm{contactDegenerateWeakRHS}\;\tilde\mu\;\tilde\nu^2\;\bar c\;h_\infty\;\mathrm{id} = 0$
under the balance condition $\tilde\mu\sigma = \tilde\nu^2$. -/
theorem contactDegenerateWeakRHS_logNormal_id {μTilde nuTildeSq cBar : ℝ} {σ : ℝ≥0}
    (hcBar : 0 < cBar) (hσ : σ ≠ 0) (hbal : μTilde * (σ : ℝ) = nuTildeSq) :
    contactDegenerateWeakRHS μTilde nuTildeSq cBar (logNormalContactDensity cBar σ) id = 0 := by
  have hσ_pos : 0 < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  set m : ℝ := Real.log cBar - (σ : ℝ)
  set C : ℝ := (√(2 * Real.pi * (σ : ℝ)))⁻¹
  have hC_nn : 0 ≤ C := by positivity
  have hh_cd : ContDiffOn ℝ 2 (logNormalContactDensity cBar σ) (Ioi 0) := by
    have heq : EqOn (logNormalContactDensity cBar σ)
        (fun x ↦ C * (x⁻¹ * Real.exp (-(Real.log x - m) ^ 2 / (2 * (σ : ℝ))))) (Ioi 0) :=
      fun c hc ↦ by rw [logNormalContactDensity_of_pos cBar σ hc, mul_inv]; ring
    refine ContDiffOn.congr ?_ heq
    have hinv : ContDiffOn ℝ 2 (fun x : ℝ ↦ x⁻¹) (Ioi 0) :=
      contDiffOn_id.inv fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne'
    have hlog : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.log x - m) (Ioi 0) :=
      (contDiffOn_id.log fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne').sub contDiffOn_const
    have hexp : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.exp (-(Real.log x - m) ^ 2 / (2 * (σ : ℝ))))
        (Ioi 0) := (((hlog.pow 2).neg).div_const (2 * (σ : ℝ))).exp
    exact contDiffOn_const.mul (hinv.mul hexp)
  have hh_int : IntegrableOn (logNormalContactDensity cBar σ) (Ioi 0) :=
    integrableOn_logNormalContactDensity cBar hσ
  have hh2_int : IntegrableOn (fun c ↦ c ^ 2 * logNormalContactDensity cBar σ c) (Ioi 0) := by
    have hpow := TauCeti.Probability.integrable_rpow_logNormalMeasure m σ 2
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hσ] at hpow
    have hwd := (integrable_withDensity_iff
      (TauCeti.Probability.measurable_logNormalPDF m σ)
      (ae_of_all _ fun x ↦ by
        rw [TauCeti.Probability.logNormalPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)).mp hpow
    have hint_full : Integrable (fun c : ℝ ↦ c ^ 2 * logNormalContactDensity cBar σ c) volume := by
      refine hwd.congr (ae_of_all _ fun c ↦ ?_)
      simp only [TauCeti.Probability.toReal_logNormalPDF, logNormalContactDensity_def, m]
      rw [← Real.rpow_natCast c 2]; push_cast; ring
    exact hint_full.integrableOn
  have hid1 : ∀ x : ℝ, deriv id x = 1 := fun x ↦ by
    change deriv (fun y : ℝ ↦ y) x = 1
    exact (hasDerivAt_id x).deriv
  have hid2 : ∀ x : ℝ, iteratedDeriv 2 (id : ℝ → ℝ) x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show (deriv (id : ℝ → ℝ)) = fun _ ↦ 1 from
      funext hid1, deriv_const']
  have hIntW : IntegrableOn (fun c ↦ (-deriv id c * (μTilde / 2) * Real.log (c / cBar) * c +
      (nuTildeSq / 2) * iteratedDeriv 2 id c * c ^ 2) * logNormalContactDensity cBar σ c)
      (Ioi 0) := by
    have hmaj : IntegrableOn (fun c ↦ |μTilde / 2| *
        (c ^ 2 / cBar * logNormalContactDensity cBar σ c +
          cBar * logNormalContactDensity cBar σ c)) (Ioi 0) := by
      refine (((hh2_int.div_const cBar).add (hh_int.const_mul cBar)).const_mul
        |μTilde / 2|).congr (ae_of_all _ fun c ↦ ?_)
      simp only [Pi.add_apply]; ring
    have hfunW : (fun c ↦ (-deriv id c * (μTilde / 2) * Real.log (c / cBar) * c +
          (nuTildeSq / 2) * iteratedDeriv 2 id c * c ^ 2) * logNormalContactDensity cBar σ c) =
        fun c ↦ (-(μTilde / 2) * Real.log (c / cBar) * c) * logNormalContactDensity cBar σ c := by
      ext c; rw [hid1 c, hid2 c]; ring
    have hm : AEStronglyMeasurable (fun c ↦
        (-deriv id c * (μTilde / 2) * Real.log (c / cBar) * c +
          (nuTildeSq / 2) * iteratedDeriv 2 id c * c ^ 2) *
          logNormalContactDensity cBar σ c) (volume.restrict (Ioi 0)) := by
      rw [hfunW]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((continuousOn_const.mul ((continuousOn_id.div_const cBar).log
        fun _ hx ↦ (div_pos hx hcBar).ne')).mul continuousOn_id).mul hh_cd.continuousOn
    refine hmaj.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c (hc : 0 < c)
    have hlog_bd : |Real.log (c / cBar)| ≤ c / cBar + cBar / c := by
      have hx : 0 < c / cBar := div_pos hc hcBar
      have h1 : Real.log (c / cBar) ≤ c / cBar + cBar / c := by
        linarith [Real.log_le_sub_one_of_pos hx, div_pos hcBar hc]
      have h2 : -Real.log (c / cBar) ≤ c / cBar + cBar / c := by
        rw [← Real.log_inv, inv_div]
        linarith [Real.log_le_sub_one_of_pos (div_pos hcBar hc), hx]
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hh_nn : 0 ≤ logNormalContactDensity cBar σ c := by
      rw [logNormalContactDensity_def]; exact TauCeti.Probability.logNormalPDFReal_nonneg _ _ _
    rw [Real.norm_eq_abs, congrFun hfunW c]
    rw [show (-(μTilde / 2) * Real.log (c / cBar) * c) * logNormalContactDensity cBar σ c =
        -((μTilde / 2) * (Real.log (c / cBar) * (c * logNormalContactDensity cBar σ c))) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hh_nn]
    calc |μTilde / 2| * (|Real.log (c / cBar)| * (c * logNormalContactDensity cBar σ c))
        ≤ |μTilde / 2| * ((c / cBar + cBar / c) * (c * logNormalContactDensity cBar σ c)) := by
          gcongr
      _ = |μTilde / 2| * (c ^ 2 / cBar * logNormalContactDensity cBar σ c +
            cBar * logNormalContactDensity cBar σ c) := by
          field_simp [hc.ne', hcBar.ne']
  have hIntS : IntegrableOn (fun c ↦
      id c * contactDegenerateStrongRHS μTilde nuTildeSq cBar
        (logNormalContactDensity cBar σ) c) (Ioi 0) := by
    refine integrableOn_zero.congr_fun (fun c hc ↦ ?_) measurableSet_Ioi
    simp [contactDegenerateStrongRHS_logNormalContactDensity hcBar hσ hbal hc]
  have hFlux0 : Tendsto (fun c ↦ id c * ((nuTildeSq / 2) *
      deriv (fun x ↦ x ^ 2 * logNormalContactDensity cBar σ x) c +
      (μTilde / 2) * c * Real.log (c / cBar) * logNormalContactDensity cBar σ c))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp [logNormalContactDensity_stationaryODE hcBar hσ hbal hc]
  have hFluxTop : Tendsto (fun c ↦ id c * ((nuTildeSq / 2) *
      deriv (fun x ↦ x ^ 2 * logNormalContactDensity cBar σ x) c +
      (μTilde / 2) * c * Real.log (c / cBar) * logNormalContactDensity cBar σ c))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    simp [logNormalContactDensity_stationaryODE hcBar hσ hbal hc]
  have hDiff0 : Tendsto (fun c ↦ deriv id c * (c ^ 2 * logNormalContactDensity cBar σ c))
      (𝓝[>] 0) (𝓝 0) := by
    have hid_c : Tendsto (fun c : ℝ ↦ C * c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid_c ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      rw [hid1 c, one_mul, logNormalContactDensity_def]
      exact mul_nonneg (sq_nonneg c) (TauCeti.Probability.logNormalPDFReal_nonneg _ _ _)
    · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      rw [hid1 c, one_mul, logNormalContactDensity_of_pos cBar σ hc, mul_inv]
      have hexp_le : Real.exp (-(Real.log c - m) ^ 2 / (2 * (σ : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      calc c ^ 2 * (c⁻¹ * (√(2 * Real.pi * (σ : ℝ)))⁻¹ *
            Real.exp (-(Real.log c - m) ^ 2 / (2 * (σ : ℝ))))
          = C * c * Real.exp (-(Real.log c - m) ^ 2 / (2 * (σ : ℝ))) := by
            dsimp only [C]; field_simp [hc.ne']
        _ ≤ C * c * 1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC_nn hc.le)
        _ = C * c := mul_one _
  have hDiffTop : Tendsto (fun c ↦ deriv id c * (c ^ 2 * logNormalContactDensity cBar σ c))
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun x : ℝ ↦ x - (x - m) ^ 2 / (2 * (σ : ℝ))) atTop atBot := by
      have hlin : Tendsto (fun x : ℝ ↦ x + (-(m + (σ : ℝ)))) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-(m + (σ : ℝ))) tendsto_id
      have hsq : Tendsto (fun x : ℝ ↦ (x + (-(m + (σ : ℝ)))) ^ 2 / (2 * (σ : ℝ))) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp hlin).atTop_div_const (by positivity)
      have hshift : Tendsto (fun x : ℝ ↦
          -((x + (-(m + (σ : ℝ)))) ^ 2 / (2 * (σ : ℝ))) + (m + (σ : ℝ) / 2)) atTop atBot :=
        tendsto_atBot_add_const_right atTop _ (tendsto_neg_atTop_atBot.comp hsq)
      refine hshift.congr fun x ↦ ?_
      field_simp [hσ_pos.ne']; ring
    have hexp_zero : Tendsto (fun c : ℝ ↦ C * Real.exp (Real.log c -
        (Real.log c - m) ^ 2 / (2 * (σ : ℝ)))) atTop (𝓝 0) := by
      have h0 := Real.tendsto_exp_atBot.comp (hpoly.comp Real.tendsto_log_atTop)
      simpa using tendsto_const_nhds.mul h0
    refine hexp_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    rw [hid1 c, one_mul, logNormalContactDensity_of_pos cBar σ hc, mul_inv, Real.exp_sub,
      Real.exp_log hc]
    dsimp only [m, C]; field_simp [hc.ne']; rw [← Real.exp_add]; simp
  rw [contactDegenerateWeakRHS_eq_strong_of_zeroFlux hcBar hh_cd contDiffOn_id hIntW hIntS
    hFlux0 hFluxTop hDiff0 hDiffTop]
  refine setIntegral_eq_zero_of_forall_eq_zero fun c hc ↦ ?_
  simp [contactDegenerateStrongRHS_logNormalContactDensity hcBar hσ hbal hc]

end Papers.arxiv_2307_00906
