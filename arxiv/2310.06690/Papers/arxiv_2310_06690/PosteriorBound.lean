module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Joint Coding-Modulation for Digital Semantic Communications via Variational
   Autoencoder", arXiv:2310.06690 (v2), https://arxiv.org/abs/2310.06690. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Disintegration.Integral
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Bayesian Posterior Disintegration and Barber–Agakov Mutual-Information Bound

This module formalizes the single-term variational posterior disintegration, conditional
Kullback–Leibler gap identity, mutual-information lower bound, and almost-everywhere posterior
matching characterization underlying Section III-A (Eqs. (5)–(6), line 370) and Appendix A
(Eqs. (21)–(22)) of `arXiv:2310.06690v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06690.posteriorKernel`, `map_swap_eq_compProd_posteriorKernel`,
  `klDiv_map_swap_compProd_eq_lintegral`, `decoderDensity`: true Bayesian posterior Markov kernel
  $p(u \mid \hat{z})$ via standard-Borel disintegration, conditional KL chain rule, and
  Radon–Nikodym variational decoder density $p_{\mathrm{de}}(u \mid \hat{z})$.
* `Papers.arxiv_2310_06690.integrable_posteriorKernel_log_decoderDensity`,
  `integral_posteriorKernel_log_decoderDensity`, `mutualInfo_ne_top_of_variational`,
  `toReal_mutualInfo_eq_klDiv_add_variational`, `variational_lower_bound`,
  `variational_lower_bound_eq_iff` (and `*_conditional` counterparts): tower integrability and
  expectation identities, exact Barber–Agakov KL gap decomposition, single-term variational lower
  bound, and a.e. posterior equality characterization.

## Source correspondence

* Section III-A, Eqs. (5)–(6) and posterior equality condition (`conference_101719.tex`,
  lines 354–371): `variational_lower_bound`, `variational_lower_bound_eq_iff`.
* Appendix A, Proof of Lemma 1, Eqs. (21)–(22) (`\label{sz}`, lines 1366–1401):
  `klDiv_map_swap_compProd_eq_lintegral`, `toReal_mutualInfo_eq_klDiv_add_variational_conditional`,
  `variational_lower_bound_conditional`, `toReal_mutualInfo_eq_klDiv_add_variational`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_06690

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

noncomputable section

/-! ### True Posterior Kernel and Variational Decoder Radon–Nikodym Density -/

section PosteriorAndDensity

variable {U ZHat : Type*} [MeasurableSpace U] [MeasurableSpace ZHat]

/-- True Bayesian posterior Markov kernel $p(u \mid \hat{z})$ disintegrating
$\rho.\mathrm{map}\ \mathrm{Prod.swap}$. -/
def posteriorKernel [StandardBorelSpace U] [Nonempty U] (ρ : Measure (U × ZHat))
    [IsFiniteMeasure ρ] : Kernel ZHat U :=
  (ρ.map Prod.swap).condKernel

/-- Definitional unfolding of `posteriorKernel`. -/
theorem posteriorKernel_def [StandardBorelSpace U] [Nonempty U] (ρ : Measure (U × ZHat))
    [IsFiniteMeasure ρ] : posteriorKernel ρ = (ρ.map Prod.swap).condKernel := (rfl)

instance isMarkovKernel_posteriorKernel [StandardBorelSpace U] [Nonempty U]
    (ρ : Measure (U × ZHat)) [IsFiniteMeasure ρ] : IsMarkovKernel (posteriorKernel ρ) := by
  rw [posteriorKernel_def]; infer_instance

/-- Disintegration $\rho.\mathrm{map}\ \mathrm{Prod.swap} = \rho_2 \otimes_m
\mathrm{posteriorKernel}\ \rho$. -/
theorem map_swap_eq_compProd_posteriorKernel [StandardBorelSpace U] [Nonempty U]
    (ρ : Measure (U × ZHat)) [IsFiniteMeasure ρ] :
    ρ.map Prod.swap = ρ.snd ⊗ₘ posteriorKernel ρ := by
  have hfst : (ρ.map Prod.swap).fst = ρ.snd := Measure.fst_map_swap
  exact ((ρ.map Prod.swap).disintegrate _).symm.trans (by rw [hfst, posteriorKernel_def])

@[simp]
theorem compProd_snd_posteriorKernel [StandardBorelSpace U] [Nonempty U]
    (ρ : Measure (U × ZHat)) [IsFiniteMeasure ρ] :
    ρ.snd ⊗ₘ posteriorKernel ρ = ρ.map Prod.swap :=
  (map_swap_eq_compProd_posteriorKernel ρ).symm

/-- Conditional KL chain rule identifying joint KL divergence against $\rho_2 \otimes_m
q_{\mathrm{de}}$ with the $\rho_2$-average of fiberwise posterior KL divergences. -/
theorem klDiv_map_swap_compProd_eq_lintegral [StandardBorelSpace U] [Nonempty U]
    (ρ : Measure (U × ZHat)) [IsFiniteMeasure ρ] (qDe : Kernel ZHat U) [IsFiniteKernel qDe] :
    klDiv (ρ.map Prod.swap) (ρ.snd ⊗ₘ qDe) =
      ∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd := by
  rw [map_swap_eq_compProd_posteriorKernel, TauCeti.klDiv_compProd_right]

/-- Finite joint KL divergence implies fiberwise absolute continuity
$\mathrm{posteriorKernel}\ \rho\ \hat{z} \ll q_{\mathrm{de}}\ \hat{z}$ a.e. -/
theorem ae_posteriorKernel_absolutelyContinuous_of_klDiv_ne_top [StandardBorelSpace U] [Nonempty U]
    {ρ : Measure (U × ZHat)} [IsFiniteMeasure ρ] {qDe : Kernel ZHat U} [IsFiniteKernel qDe]
    (hKL_fin : klDiv (ρ.map Prod.swap) (ρ.snd ⊗ₘ qDe) ≠ ⊤) :
    ∀ᵐ zHat ∂ρ.snd, posteriorKernel ρ zHat ≪ qDe zHat := by
  have hac := (klDiv_ne_top_iff.mp hKL_fin).1
  rw [map_swap_eq_compProd_posteriorKernel] at hac
  exact Measure.absolutelyContinuous_compProd_right_iff.mp hac

/-- Real-valued Radon–Nikodym density $((q_{\mathrm{de}}\ \hat{z}).\mathrm{rnDeriv}\ m_U\ u)$ of a
variational decoder kernel $q_{\mathrm{de}}$ with respect to reference measure $m_U$. -/
def decoderDensity (mU : Measure U) (qDe : Kernel ZHat U) (zHat : ZHat) (u : U) : ℝ :=
  ((qDe zHat).rnDeriv mU u).toReal

/-- Definitional unfolding of `decoderDensity`. -/
theorem decoderDensity_def (mU : Measure U) (qDe : Kernel ZHat U) (zHat : ZHat) (u : U) :
    decoderDensity mU qDe zHat u = ((qDe zHat).rnDeriv mU u).toReal := (rfl)

@[simp]
theorem decoderDensity_nonneg (mU : Measure U) (qDe : Kernel ZHat U) (zHat : ZHat) (u : U) :
    0 ≤ decoderDensity mU qDe zHat u := ENNReal.toReal_nonneg

end PosteriorAndDensity

/-! ### Exact Single-Term Variational KL Identity, Lower Bound, and Equality Characterization -/

section SingleTermVariational

variable {U ZHat : Type*} [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
  [MeasurableSpace ZHat]

/-- Outer $\rho_2$-integrability of the fiberwise posterior expectation of
$\log \mathrm{decoderDensity}$ under joint $\rho$-integrability. -/
theorem integrable_posteriorKernel_log_decoderDensity {ρ : Measure (U × ZHat)} [IsFiniteMeasure ρ]
    {mU : Measure U} {qDe : Kernel ZHat U}
    (hInt_dec : Integrable (fun p : U × ZHat ↦ Real.log (decoderDensity mU qDe p.2 p.1)) ρ) :
    Integrable (fun zHat ↦
      ∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ρ.snd := by
  let g : ZHat × U → ℝ := fun q ↦ Real.log (decoderDensity mU qDe q.1 q.2)
  have hg : Integrable g (ρ.map Prod.swap) :=
    (integrable_map_equiv MeasurableEquiv.prodComm g).mpr hInt_dec
  have h1 := hg.integral_condKernel
  rwa [Measure.fst_map_swap] at h1

/-- Tower-property identity equating the nested $\rho_2$ / `posteriorKernel` integral of
$\log \mathrm{decoderDensity}$ with the joint integral against $\rho$. -/
theorem integral_posteriorKernel_log_decoderDensity {ρ : Measure (U × ZHat)} [IsFiniteMeasure ρ]
    {mU : Measure U} {qDe : Kernel ZHat U}
    (hInt_dec : Integrable (fun p : U × ZHat ↦ Real.log (decoderDensity mU qDe p.2 p.1)) ρ) :
    (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd) =
      ∫ p, Real.log (decoderDensity mU qDe p.2 p.1) ∂ρ := by
  let g : ZHat × U → ℝ := fun q ↦ Real.log (decoderDensity mU qDe q.1 q.2)
  have hg_swap : Integrable g (ρ.map MeasurableEquiv.prodComm) :=
    (integrable_map_equiv MeasurableEquiv.prodComm g).mpr hInt_dec
  have hcomp : ρ.map MeasurableEquiv.prodComm = ρ.snd ⊗ₘ posteriorKernel ρ :=
    map_swap_eq_compProd_posteriorKernel ρ
  rw [hcomp] at hg_swap
  exact (Measure.integral_compProd hg_swap).symm.trans
    (by rw [← hcomp, integral_map_equiv MeasurableEquiv.prodComm g]; rfl)

private lemma cond_and_outer_integrable_of_joint {ρ : Measure (U × ZHat)} [IsFiniteMeasure ρ]
    {mU : Measure U} {qDe : Kernel ZHat U}
    (hInt_dec : Integrable (fun p : U × ZHat ↦ Real.log (decoderDensity mU qDe p.2 p.1)) ρ) :
    (∀ᵐ zHat ∂ρ.snd,
        Integrable (fun u ↦ Real.log (decoderDensity mU qDe zHat u)) (posteriorKernel ρ zHat)) ∧
      Integrable (fun zHat ↦
        ∫ u, ‖Real.log (decoderDensity mU qDe zHat u)‖ ∂posteriorKernel ρ zHat) ρ.snd := by
  let g : ZHat × U → ℝ := fun q ↦ Real.log (decoderDensity mU qDe q.1 q.2)
  have hg : Integrable g (ρ.map Prod.swap) :=
    (integrable_map_equiv MeasurableEquiv.prodComm g).mpr hInt_dec
  have hfst : (ρ.map Prod.swap).fst = ρ.snd := Measure.fst_map_swap
  have h1 := hg.condKernel_ae; have h2 := hg.integral_norm_condKernel
  rw [hfst] at h1 h2; exact ⟨h1, h2⟩

private lemma rnDeriv_prod_right_of_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [SigmaFinite ν] {μ m : Measure β} [SigmaFinite μ] [SigmaFinite m] (h : μ ≪ m) :
    (ν.prod μ).rnDeriv (ν.prod m) =ᵐ[ν.prod m] fun p : α × β ↦ μ.rnDeriv m p.2 := by
  have h1 := prod_withDensity (μ := ν) (ν := m) (f := 1) measurable_const
    (Measure.measurable_rnDeriv μ m)
  have hwd : ν.prod μ = (ν.prod m).withDensity (fun p : α × β ↦ μ.rnDeriv m p.2) := by
    simpa [withDensity_one, Measure.withDensity_rnDeriv_eq μ m h] using h1
  exact hwd ▸ Measure.rnDeriv_withDensity (ν.prod m)
    ((Measure.measurable_rnDeriv μ m).comp measurable_snd)

variable {ρ : Measure (U × ZHat)} [IsProbabilityMeasure ρ]
  {mU : Measure U} [SigmaFinite mU] {qDe : Kernel ZHat U} [IsMarkovKernel qDe]

omit [StandardBorelSpace U] [Nonempty U] in
private lemma map_swap_ac_prod_marginals (hAC_marg : ρ.fst ≪ mU)
    (hγR : ρ.map Prod.swap ≪ ρ.snd.prod mU) : ρ.map Prod.swap ≪ ρ.snd.prod ρ.fst := by
  set γ := ρ.map Prod.swap
  let N : Set U := {u | ρ.fst.rnDeriv mU u = 0}
  have hN_meas : MeasurableSet N :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv ρ.fst mU) measurable_const
  have hN_null : ρ.fst N = 0 := by
    have hpos := Measure.rnDeriv_pos hAC_marg
    rw [ae_iff] at hpos; convert hpos using 2; ext u; simp [N, pos_iff_ne_zero]
  have hγ_univN : γ (Set.univ ×ˢ N) = 0 := by
    have hpre : (Set.univ : Set ZHat) ×ˢ N = Prod.snd ⁻¹' N := by ext ⟨_, _⟩; simp
    rw [hpre, ← Measure.map_apply measurable_snd hN_meas]
    change γ.snd N = 0
    rwa [Measure.snd_map_swap]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  let s' : Set (ZHat × U) := s \ (Set.univ ×ˢ N)
  have hs' : MeasurableSet s' := hs.diff (MeasurableSet.univ.prod hN_meas)
  have h0' : (ρ.snd.prod ρ.fst) s' = 0 := measure_mono_null Set.sdiff_subset h0
  have hR_s' : (ρ.snd.prod mU) s' = 0 := by
    rw [Measure.prod_apply hs',
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hs')] at h0' ⊢
    filter_upwards [h0'] with zHat hz0
    simp only [Pi.zero_apply] at hz0 ⊢
    have hwd : ρ.fst (Prod.mk zHat ⁻¹' s') =
        ∫⁻ u in Prod.mk zHat ⁻¹' s', ρ.fst.rnDeriv mU u ∂mU := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ.fst mU hAC_marg]
      exact withDensity_apply _ (hs'.preimage measurable_prodMk_left)
    rw [hwd, lintegral_eq_zero_iff (Measure.measurable_rnDeriv ρ.fst mU)] at hz0
    have hz0' : ∀ᵐ u ∂mU, u ∈ Prod.mk zHat ⁻¹' s' → ρ.fst.rnDeriv mU u = 0 :=
      (ae_restrict_iff' (hs'.preimage measurable_prodMk_left)).mp hz0
    rw [← compl_mem_ae_iff]
    filter_upwards [hz0'] with u hu hus' using hus'.2 ⟨trivial, hu hus'⟩
  have hsub : s ⊆ (Set.univ ×ˢ N) ∪ s' := fun q hq ↦
    if hqN : q ∈ Set.univ ×ˢ N then Or.inl hqN else Or.inr ⟨hq, hqN⟩
  exact measure_mono_null hsub (measure_union_null hγ_univN (hγR hR_s'))

private lemma barber_agakov_core (hAC_marg : ρ.fst ≪ mU)
    (hInt_marg : Integrable
      (fun u ↦ (ρ.fst.rnDeriv mU u).toReal * Real.log ((ρ.fst.rnDeriv mU u).toReal)) mU)
    (hAC_dec : ∀ᵐ zHat ∂ρ.snd, qDe zHat ≪ mU)
    (hKL_fin : klDiv (ρ.map Prod.swap) (ρ.snd ⊗ₘ qDe) ≠ ⊤)
    (hInt_cond : ∀ᵐ zHat ∂ρ.snd,
      Integrable (fun u ↦ Real.log (decoderDensity mU qDe zHat u)) (posteriorKernel ρ zHat))
    (hInt_outer : Integrable
      (fun zHat ↦ ∫ u, ‖Real.log (decoderDensity mU qDe zHat u)‖ ∂posteriorKernel ρ zHat)
      ρ.snd) :
    mutualInfo ρ ≠ ⊤ ∧
      Integrable
        (fun zHat ↦ ∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat)
        ρ.snd ∧
      (mutualInfo ρ).toReal =
        (∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd).toReal +
          (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat)
            ∂ρ.snd) +
          (relDiffEntropy mU ρ.fst).toReal := by
  let γ : Measure (ZHat × U) := ρ.map Prod.swap
  have hγ_prob : IsProbabilityMeasure γ :=
    ⟨by rw [Measure.map_apply measurable_swap .univ, Set.preimage_univ, measure_univ]⟩
  let π : Measure (ZHat × U) := ρ.snd ⊗ₘ qDe
  let π₀ : Measure (ZHat × U) := ρ.snd.prod ρ.fst
  let R : Measure (ZHat × U) := ρ.snd.prod mU
  obtain ⟨hγπ, hint_γπ⟩ := klDiv_ne_top_iff.mp (hKL_fin : klDiv γ π ≠ ⊤)
  have hAC_post_q := ae_posteriorKernel_absolutelyContinuous_of_klDiv_ne_top hKL_fin
  have hπR : π ≪ R := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0
    rw [Measure.compProd_apply hs,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)]
    filter_upwards [hAC_dec, h0] with zHat hz_ac hz0 using hz_ac hz0
  have hγR : γ ≪ R := hγπ.trans hπR
  have hγπ₀ : γ ≪ π₀ := map_swap_ac_prod_marginals hAC_marg hγR
  let m₀ : Measure U := mU.toFinite
  let η₀ : Kernel ZHat U := Kernel.const ZHat m₀
  let R₀ : Measure (ZHat × U) := ρ.snd ⊗ₘ η₀
  have hR₀_eq : R₀ = ρ.snd.prod m₀ := Measure.compProd_const
  have hm₀_ac : m₀ ≪ mU := toFinite_absolutelyContinuous mU
  have hmU_ac : mU ≪ m₀ := absolutelyContinuous_toFinite mU
  have hRR₀ : R ≪ R₀ := by
    rw [hR₀_eq]
    have h1 := prod_withDensity (μ := ρ.snd) (ν := m₀) (f := 1) measurable_const
      (Measure.measurable_rnDeriv mU m₀)
    have hwd : R = (ρ.snd.prod m₀).withDensity (fun q : ZHat × U ↦ mU.rnDeriv m₀ q.2) := by
      simpa [R, withDensity_one, Measure.withDensity_rnDeriv_eq mU m₀ hmU_ac] using h1
    exact hwd ▸ withDensity_absolutelyContinuous _ _
  let F : ZHat × U → ℝ≥0∞ := fun q ↦ qDe.rnDeriv η₀ q.1 q.2 * m₀.rnDeriv mU q.2
  have hF_meas : Measurable F :=
    (Kernel.measurable_rnDeriv qDe η₀).mul ((Measure.measurable_rnDeriv m₀ mU).comp measurable_snd)
  have hπR_rn : π.rnDeriv R =ᵐ[R] F := by
    have h1 : π.rnDeriv R₀ =ᵐ[R] fun q : ZHat × U ↦ qDe.rnDeriv η₀ q.1 q.2 :=
      hRR₀.ae_le (rnDeriv_measure_compProd_right ρ.snd qDe η₀)
    have h2 : R₀.rnDeriv R =ᵐ[R] fun q : ZHat × U ↦ m₀.rnDeriv mU q.2 :=
      hR₀_eq ▸ rnDeriv_prod_right_of_ac ρ.snd hm₀_ac
    filter_upwards [(Measure.rnDeriv_mul_rnDeriv (hπR.trans hRR₀)).symm, h1, h2] with q hm hq1 hq2
    rw [hm, Pi.mul_apply, hq1, hq2]
  let gF : ZHat × U → ℝ := fun q ↦ Real.log (F q).toReal
  have hllr_πR : llr π R =ᵐ[γ] gF := by
    filter_upwards [hγR.ae_le hπR_rn] with q hq
    change Real.log ((π.rnDeriv R q).toReal) = Real.log (F q).toReal; rw [hq]
  have hF_fiber : ∀ zHat, (fun u ↦ F (zHat, u)) =ᵐ[mU] (qDe zHat).rnDeriv mU := fun zHat ↦ by
    rw [← ae_toFinite]
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := qDe) (η := η₀) (a := zHat),
      Measure.rnDeriv_mul_rnDeriv' (μ := qDe zHat) hm₀_ac] with u hu1 hu2
    simpa [F, η₀, m₀, Kernel.const_apply, Pi.mul_apply, hu1] using hu2
  have hgF_ae_post : ∀ᵐ zHat ∂ρ.snd, (fun u ↦ gF (zHat, u)) =ᵐ[posteriorKernel ρ zHat]
      fun u ↦ Real.log (decoderDensity mU qDe zHat u) := by
    filter_upwards [hAC_post_q, hAC_dec] with zHat hpost hdec
    filter_upwards [(hpost.trans hdec).ae_le (hF_fiber zHat)] with u hu
    simp [gF, decoderDensity_def, hu]
  have hgF_int_comp : Integrable gF (ρ.snd ⊗ₘ posteriorKernel ρ) := by
    rw [Measure.integrable_compProd_iff hF_meas.ennreal_toReal.log.aestronglyMeasurable]
    refine ⟨?_, hInt_outer.congr ?_⟩
    · filter_upwards [hgF_ae_post, hInt_cond] with _ hae hint using (integrable_congr hae).mpr hint
    · filter_upwards [hgF_ae_post] with _ hae
      exact integral_congr_ae (hae.mono fun _ hu ↦ congrArg norm hu.symm)
  have hgF_int_γ : Integrable gF γ := by
    change Integrable gF (ρ.map Prod.swap)
    rwa [map_swap_eq_compProd_posteriorKernel]
  have hint_πR : Integrable (llr π R) γ := (integrable_congr hllr_πR).mpr hgF_int_γ
  have hint_outer_dec : Integrable
      (fun zHat ↦ ∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ρ.snd := by
    have hfst : γ.fst = ρ.snd := Measure.fst_map_swap
    have h1 : Integrable (fun zHat ↦ ∫ u, gF (zHat, u) ∂posteriorKernel ρ zHat) ρ.snd := by
      rw [← hfst]; exact hgF_int_γ.integral_condKernel
    exact h1.congr (hgF_ae_post.mono fun _ hae ↦ integral_congr_ae hae)
  have hint_πR_eq : ∫ q, llr π R q ∂γ =
      ∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd := by
    rw [integral_congr_ae hllr_πR]
    change ∫ q, gF q ∂(ρ.map Prod.swap) = _
    rw [map_swap_eq_compProd_posteriorKernel, Measure.integral_compProd hgF_int_comp]
    exact integral_congr_ae (hgF_ae_post.mono fun _ hae ↦ integral_congr_ae hae)
  have hllr_π₀R : llr π₀ R =ᵐ[γ] fun q : ZHat × U ↦ llr ρ.fst mU q.2 := by
    filter_upwards [hγR.ae_le (rnDeriv_prod_right_of_ac ρ.snd hAC_marg)] with q hq
    change Real.log ((π₀.rnDeriv R q).toReal) = Real.log ((ρ.fst.rnDeriv mU q.2).toReal); rw [hq]
  have hint_llr_fst : Integrable (llr ρ.fst mU) ρ.fst :=
    (integrable_rnDeriv_mul_log_iff hAC_marg).mp hInt_marg
  have hsnd_γ : γ.map Prod.snd = ρ.fst := by rw [← Measure.snd, Measure.snd_map_swap]
  have hint_marg_γ : Integrable (fun q : ZHat × U ↦ llr ρ.fst mU q.2) γ :=
    (integrable_map_measure (measurable_llr ρ.fst mU).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (hsnd_γ.symm ▸ hint_llr_fst)
  have hint_marg_eq : ∫ q, llr ρ.fst mU q.2 ∂γ = ∫ u, llr ρ.fst mU u ∂ρ.fst := by
    simpa [hsnd_γ] using (integral_map measurable_snd.aemeasurable
      (measurable_llr ρ.fst mU).aestronglyMeasurable (μ := γ)).symm
  have hllr_eq : llr γ π₀ =ᵐ[γ] fun q ↦ (llr γ π q + llr π R q) - llr ρ.fst mU q.2 := by
    filter_upwards [TauCeti.llr_add_llr hγπ hγR, TauCeti.llr_add_llr hγπ₀ hγR, hllr_π₀R]
      with q h1 h2 h3
    simp only [Pi.add_apply] at h1 h2; linarith
  have hint_12 : Integrable (fun q ↦ llr γ π q + llr π R q) γ := hint_γπ.add hint_πR
  have hint_γπ₀ : Integrable (llr γ π₀) γ :=
    (integrable_congr hllr_eq).mpr (hint_12.sub hint_marg_γ)
  have hmi_eq : mutualInfo ρ = klDiv γ π₀ := by
    rw [← mutualInfo_swap ρ, mutualInfo_def]
    simp [γ, π₀, Measure.fst_map_swap, Measure.snd_map_swap]
  have hent_eq : (relDiffEntropy mU ρ.fst).toReal = -∫ u, llr ρ.fst mU u ∂ρ.fst := by
    rw [relDiffEntropy_eq_neg_integral_llr hAC_marg hInt_marg, EReal.toReal_coe]
  refine ⟨hmi_eq ▸ klDiv_ne_top hγπ₀ hint_γπ₀, hint_outer_dec, ?_⟩
  rw [hmi_eq, toReal_klDiv_of_measure_eq hγπ₀ (by simp), integral_congr_ae hllr_eq,
    integral_sub hint_12 hint_marg_γ, integral_add hint_γπ hint_πR,
    ← toReal_klDiv_of_measure_eq hγπ (by simp), ← klDiv_map_swap_compProd_eq_lintegral,
    hint_πR_eq, hint_marg_eq, hent_eq]
  ring

section Conditional

variable (hAC_marg : ρ.fst ≪ mU)
  (hInt_marg : Integrable
    (fun u ↦ (ρ.fst.rnDeriv mU u).toReal * Real.log ((ρ.fst.rnDeriv mU u).toReal)) mU)
  (hAC_dec : ∀ᵐ zHat ∂ρ.snd, qDe zHat ≪ mU)
  (hKL_fin : klDiv (ρ.map Prod.swap) (ρ.snd ⊗ₘ qDe) ≠ ⊤)
  (hInt_cond : ∀ᵐ zHat ∂ρ.snd,
    Integrable (fun u ↦ Real.log (decoderDensity mU qDe zHat u)) (posteriorKernel ρ zHat))
  (hInt_outer : Integrable
    (fun zHat ↦ ∫ u, ‖Real.log (decoderDensity mU qDe zHat u)‖ ∂posteriorKernel ρ zHat) ρ.snd)
include hAC_marg hInt_marg hAC_dec hKL_fin hInt_cond hInt_outer

/-- **Exact Barber–Agakov variational KL gap identity** under conditional integrability. -/
theorem toReal_mutualInfo_eq_klDiv_add_variational_conditional :
    (mutualInfo ρ).toReal =
      (∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd).toReal +
        (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd) +
        (relDiffEntropy mU ρ.fst).toReal :=
  (barber_agakov_core hAC_marg hInt_marg hAC_dec hKL_fin hInt_cond hInt_outer).2.2

/-- **Single-term variational mutual-information lower bound** under conditional integrability. -/
theorem variational_lower_bound_conditional :
    (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd) +
        (relDiffEntropy mU ρ.fst).toReal ≤ (mutualInfo ρ).toReal := by
  rw [toReal_mutualInfo_eq_klDiv_add_variational_conditional hAC_marg hInt_marg hAC_dec hKL_fin
    hInt_cond hInt_outer]
  linarith [ENNReal.toReal_nonneg
    (a := ∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd)]

end Conditional

section Joint

variable (hAC_marg : ρ.fst ≪ mU)
  (hInt_marg : Integrable
    (fun u ↦ (ρ.fst.rnDeriv mU u).toReal * Real.log ((ρ.fst.rnDeriv mU u).toReal)) mU)
  (hAC_dec : ∀ᵐ zHat ∂ρ.snd, qDe zHat ≪ mU)
  (hKL_fin : klDiv (ρ.map Prod.swap) (ρ.snd ⊗ₘ qDe) ≠ ⊤)
  (hInt_dec : Integrable (fun p : U × ZHat ↦ Real.log (decoderDensity mU qDe p.2 p.1)) ρ)
include hAC_marg hInt_marg hAC_dec hKL_fin hInt_dec

/-- Finiteness of `mutualInfo ρ` under joint $\rho$-integrability of the decoder log-density. -/
theorem mutualInfo_ne_top_of_variational : mutualInfo ρ ≠ ⊤ := by
  obtain ⟨hc, ho⟩ := cond_and_outer_integrable_of_joint hInt_dec
  exact (barber_agakov_core hAC_marg hInt_marg hAC_dec hKL_fin hc ho).1

/-- **Exact Barber–Agakov variational KL gap identity** under joint $\rho$-integrability. -/
theorem toReal_mutualInfo_eq_klDiv_add_variational :
    (mutualInfo ρ).toReal =
      (∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd).toReal +
        (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd) +
        (relDiffEntropy mU ρ.fst).toReal := by
  obtain ⟨hc, ho⟩ := cond_and_outer_integrable_of_joint hInt_dec
  exact toReal_mutualInfo_eq_klDiv_add_variational_conditional hAC_marg hInt_marg hAC_dec hKL_fin
    hc ho

/-- **Single-term variational mutual-information lower bound** under joint $\rho$-integrability. -/
theorem variational_lower_bound :
    (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd) +
        (relDiffEntropy mU ρ.fst).toReal ≤ (mutualInfo ρ).toReal := by
  obtain ⟨hc, ho⟩ := cond_and_outer_integrable_of_joint hInt_dec
  exact variational_lower_bound_conditional hAC_marg hInt_marg hAC_dec hKL_fin hc ho

/-- **Sharp equality characterization** for the single-term variational lower bound. -/
theorem variational_lower_bound_eq_iff :
    (∫ zHat, (∫ u, Real.log (decoderDensity mU qDe zHat u) ∂posteriorKernel ρ zHat) ∂ρ.snd) +
        (relDiffEntropy mU ρ.fst).toReal = (mutualInfo ρ).toReal ↔
      ∀ᵐ zHat ∂ρ.snd, posteriorKernel ρ zHat = qDe zHat := by
  rw [toReal_mutualInfo_eq_klDiv_add_variational hAC_marg hInt_marg hAC_dec hKL_fin hInt_dec]
  set D : ℝ≥0∞ := ∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd
  have hD_fin : D ≠ ⊤ := by
    rw [show D = ∫⁻ zHat, klDiv (posteriorKernel ρ zHat) (qDe zHat) ∂ρ.snd from rfl,
      ← klDiv_map_swap_compProd_eq_lintegral]
    exact hKL_fin
  have htr : ∀ {b : ℝ}, b = D.toReal + b ↔ D.toReal = 0 := fun {_} ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [add_assoc, htr, ENNReal.toReal_eq_zero_iff, or_iff_left hD_fin,
    lintegral_eq_zero_iff (Kernel.measurable_klDiv (posteriorKernel ρ) qDe)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]

end Joint

end SingleTermVariational

end

end Papers.arxiv_2310_06690
