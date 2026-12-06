module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v1),
   https://arxiv.org/abs/2307.12007v1, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12007.PositiveTypeSpaces

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.OrderClosed
import Papers.arxiv_2307_12007.RestrictedProducts
import TauCeti.MeasureTheory.Group.SigmaCompactSupport
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Fourier Inversion on $V^1(G)$

This module formalizes Theorem 1.3.3 (`main.tex` lines 278–283) of Subham De,
*Meromorphic Continuation Of Global Zeta Function For Number Fields* (`arXiv:2307.12007v1`), in
Lean with standard Lean axioms:

* **Integrability of $\hat{f}$ and Fourier inversion**: via Bochner's theorem,
  self-convolution inversion, and Stone–Weierstrass density on $C_0(\widehat{G})$
  (`Papers.arxiv_2307_12007.PositiveTypeSpaces`), we prove that every $f \in V^1(G)$ has
  integrable Fourier transform $\hat{f} \in L^1(\widehat{G}, d\chi)$ and satisfies the pointwise
  inversion formula
  $$f(g) = \int_{\widehat{G}} \hat{f}(\chi)\,\chi(g)\,d\chi,$$
  both for general locally compact Hausdorff abelian groups and for restricted direct products
  $G = \prod'_\nu G_\nu$.

(The companion module `Papers.arxiv_2307_12007.FourierInversionCounterexample` constructs the
Rudin–Shapiro counterexample on `Circle` showing why unguarded Proposition 1.3.2(iii) requires
local ramified Fourier-integrability hypotheses.)

## Main declarations

* `Papers.arxiv_2307_12007.integrable_l1FourierTransform_of_mem_positiveTypeL1`,
  `Papers.arxiv_2307_12007.fourierInversion_of_mem_positiveTypeL1`,
  `Papers.arxiv_2307_12007.fourierInversion_restrictedDirectProduct_of_mem_positiveTypeL1`:
  integrability of $\hat{f}$ and the Fourier inversion formula on $V^1(G)$ for
  locally compact Hausdorff abelian groups and restricted direct products.

## Source correspondence

* Section 1.3 (`arXiv:2307.12007v1`, lines 278–283):
  - Theorem 1.3.3 (line 280): `integrable_l1FourierTransform_of_mem_positiveTypeL1`,
    `fourierInversion_of_mem_positiveTypeL1`,
    `fourierInversion_restrictedDirectProduct_of_mem_positiveTypeL1`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure PontryaginDual Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Pointwise RestrictedProduct ZeroAtInfty

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Integrability of $\hat{f}$ on $V^1(G)$ and Fourier Inversion -/

section FourierInversionV1

variable {G₀ : Type*} [CommGroup G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
  [LocallyCompactSpace G₀] [T2Space G₀] [MeasurableSpace G₀] [BorelSpace G₀]

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; exact (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

omit [IsTopologicalGroup G₀] [T2Space G₀] [MeasurableSpace G₀] [BorelSpace G₀] in
private lemma continuous_integral_pontryaginDual
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]
    (σ : FiniteMeasure (PontryaginDual G₀)) (hσ : σ.toMeasure.InnerRegular) :
    Continuous fun x : G₀ ↦ ∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂σ.toMeasure := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcomp_ex : ∃ K : Set (PontryaginDual G₀), IsCompact K ∧
      σ.toMeasure (univ \ K) < ENNReal.ofReal (ε / 4) := by
    rcases eq_zero_or_pos (σ.toMeasure univ) with h0 | hpos
    · exact ⟨∅, isCompact_empty, by simp [h0, hε]⟩
    · have hinner := hσ.innerRegular.measure_eq_iSup MeasurableSet.univ
      have heps : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hlt : σ.toMeasure univ - ENNReal.ofReal (ε / 4) <
          ⨆ (K ⊆ univ) (_ : IsCompact K), σ.toMeasure K := by
        rw [← hinner]
        exact ENNReal.sub_lt_self (measure_ne_top _ _) hpos.ne' heps.ne'
      obtain ⟨K, hlt₁⟩ := lt_iSup_iff.mp hlt
      obtain ⟨_, hlt₂⟩ := lt_iSup_iff.mp hlt₁
      obtain ⟨hK_comp, hK_gt⟩ := lt_iSup_iff.mp hlt₂
      refine ⟨K, hK_comp, ?_⟩
      rw [measure_sdiff (subset_univ K) hK_comp.isClosed.nullMeasurableSet
        hK_comp.measure_lt_top.ne]
      have hadd : σ.toMeasure univ < ENNReal.ofReal (ε / 4) + σ.toMeasure K := by
        rcases le_or_gt (ENNReal.ofReal (ε / 4)) (σ.toMeasure univ) with hle | hgt
        · rw [add_comm]
          exact (ENNReal.sub_lt_iff_lt_right ENNReal.ofReal_ne_top hle).mp hK_gt
        · exact lt_of_lt_of_le hgt le_self_add
      exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ K)) hadd
  obtain ⟨K, hK_comp, hK_lt⟩ := hcomp_ex
  let δ : ℝ := ε / (2 * (σ.toMeasure.real univ + 1))
  have hδ_pos : 0 < δ := by positivity
  have heval_cont : Continuous (fun p : PontryaginDual G₀ × G₀ ↦ (p.1 p.2 : ℂ)) :=
    continuous_subtype_val.comp (continuous_eval (F := G₀ →ₜ* Circle))
  have hF_cont : Continuous fun p : PontryaginDual G₀ × G₀ ↦
      ‖(p.1 p.2 : ℂ) - (p.1 x₀ : ℂ)‖ :=
    (heval_cont.sub (heval_cont.comp (continuous_fst.prodMk continuous_const))).norm
  have hW_open : IsOpen {p : PontryaginDual G₀ × G₀ | ‖(p.1 p.2 : ℂ) - (p.1 x₀ : ℂ)‖ < δ} :=
    isOpen_lt hF_cont continuous_const
  have hsub : K ×ˢ ({x₀} : Set G₀) ⊆
      {p : PontryaginDual G₀ × G₀ | ‖(p.1 p.2 : ℂ) - (p.1 x₀ : ℂ)‖ < δ} := by
    rintro ⟨χ, x⟩ ⟨_, rfl⟩
    simp [hδ_pos]
  obtain ⟨U, V, _, hV_open, hKU, hx₀V, hUV⟩ :=
    generalized_tube_lemma hK_comp isCompact_singleton hW_open hsub
  have hV_nhds : V ∈ 𝓝 x₀ := hV_open.mem_nhds (hx₀V rfl)
  filter_upwards [hV_nhds] with x hx
  have hint : ∀ y : G₀, Integrable (fun χ : PontryaginDual G₀ ↦ (χ y : ℂ)) σ.toMeasure :=
    fun y ↦ Integrable.of_bound
      (TauCeti.PontryaginDual.continuous_coe_eval_const y).aestronglyMeasurable 1
      (.of_forall fun χ ↦ by rw [Circle.norm_coe])
  rw [dist_eq_norm, ← integral_sub (hint x) (hint x₀)]
  have hdiff_int : Integrable (fun χ : PontryaginDual G₀ ↦ ‖(χ x : ℂ) - (χ x₀ : ℂ)‖)
      σ.toMeasure := ((hint x).sub (hint x₀)).norm
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  calc ‖∫ χ : PontryaginDual G₀, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ.toMeasure‖
      ≤ ∫ χ : PontryaginDual G₀, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ∂σ.toMeasure :=
        norm_integral_le_integral_norm _
    _ = (∫ χ in K, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ∂σ.toMeasure) +
          ∫ χ in Kᶜ, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ∂σ.toMeasure :=
        (integral_add_compl hK_meas hdiff_int).symm
    _ ≤ (∫ _ in K, δ ∂σ.toMeasure) + ∫ _ in Kᶜ, (2 : ℝ) ∂σ.toMeasure := by
        refine add_le_add ?_ ?_
        · refine setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const) hK_meas
            fun χ hχK ↦ le_of_lt (hUV (⟨hKU hχK, hx⟩ : (χ, x) ∈ U ×ˢ V))
        · refine setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const) hK_meas.compl
            fun χ _ ↦ ?_
          calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ ‖(χ x : ℂ)‖ + ‖(χ x₀ : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [Circle.norm_coe, Circle.norm_coe]; norm_num
    _ = δ * σ.toMeasure.real K + 2 * σ.toMeasure.real Kᶜ := by
        simp [smul_eq_mul, mul_comm]
    _ < ε := by
        have hK_le : σ.toMeasure.real K ≤ σ.toMeasure.real univ :=
          measureReal_mono (subset_univ K)
        have h1 : δ * σ.toMeasure.real K < ε / 2 := by
          have hden : (0 : ℝ) < σ.toMeasure.real univ + 1 := by positivity
          calc δ * σ.toMeasure.real K
              ≤ δ * σ.toMeasure.real univ := mul_le_mul_of_nonneg_left hK_le hδ_pos.le
            _ < δ * (σ.toMeasure.real univ + 1) :=
                mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
            _ = ε / 2 := by dsimp only [δ]; field_simp [hden.ne']
        have h2 : 2 * σ.toMeasure.real Kᶜ < ε / 2 := by
          have hKc : σ.toMeasure.real Kᶜ < ε / 4 := by
            rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ε / 4)]
            refine ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ?_
            rwa [← Set.compl_eq_univ_sdiff] at hK_lt
          linarith
        linarith

private lemma integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integral duality between `l1FourierTransform μ₀ f` and Bochner measures for `selfConv μ₀ k`. -/
private lemma integral_l1FourierTransform_selfConv_mul_eq (μ₀ : Measure G₀)
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]
    [μ₀.IsHaarMeasure] [μ₀.Regular]
    {f : G₀ → ℂ} (hf_int : Integrable f μ₀)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (σ : ι → FiniteMeasure (PontryaginDual G₀))
    (hσ_reg : ∀ i : ι, (σ i).toMeasure.InnerRegular)
    (hf_rep : ∀ x : G₀, f x = ∑ i ∈ s, c i * ∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure)
    (k : C_c(G₀, ℂ)) :
    ∫ χ : PontryaginDual G₀,
        ((‖l1FourierTransform μ₀ k χ‖ ^ 2 : ℝ) : ℂ) * l1FourierTransform μ₀ f χ
          ∂(plancherelMeasure μ₀) =
      ∑ i ∈ s, c i * ∫ χ : PontryaginDual G₀,
        ((‖l1FourierTransform μ₀ k χ‖ ^ 2 : ℝ) : ℂ) ∂(σ i).toMeasure := by
  let h : C_c(G₀, ℂ) :=
    ⟨⟨PontryaginDual.selfConv μ₀ k, PontryaginDual.continuous_selfConv μ₀ k⟩,
      PontryaginDual.hasCompactSupport_selfConv μ₀ k⟩
  have hh_hat : ∀ χ : PontryaginDual G₀,
      l1FourierTransform μ₀ h χ = ((‖l1FourierTransform μ₀ k χ‖ ^ 2 : ℝ) : ℂ) :=
    fun χ ↦ PontryaginDual.l1FourierTransform_selfConv μ₀ k χ
  simp_rw [← hh_hat]
  have hh_hat_int : Integrable (l1FourierTransform μ₀ h) (plancherelMeasure μ₀) := by
    have heq : l1FourierTransform μ₀ h =
        fun χ ↦ ((‖l1FourierTransform μ₀ k χ‖ ^ 2 : ℝ) : ℂ) := funext hh_hat
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp
      (PontryaginDual.integrable_norm_sq_l1FourierTransform μ₀ k)
  have h1 : (∫ χ : PontryaginDual G₀,
      l1FourierTransform μ₀ h χ * l1FourierTransform μ₀ f χ ∂(plancherelMeasure μ₀)) =
      ∫ x : G₀, f x * h x⁻¹ ∂μ₀ := by
    obtain ⟨H, hH_sc, hf_off⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero
      (μ := μ₀) (ι := Unit) (fun _ ↦ hf_int.aefinStronglyMeasurable)
    obtain ⟨Hhat, hHhat_sc, hh_off⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero
      (μ := plancherelMeasure μ₀) (ι := Unit) (fun _ ↦ hh_hat_int.aefinStronglyMeasurable)
    have hf_ae : ∀ᵐ x ∂μ₀, x ∉ (H : Set G₀) → f x = 0 :=
      (ae_restrict_iff' H.isOpen.measurableSet.compl).mp (hf_off ())
    have hh_ae : ∀ᵐ χ ∂(plancherelMeasure μ₀),
        χ ∉ (Hhat : Set (PontryaginDual G₀)) → l1FourierTransform μ₀ h χ = 0 :=
      (ae_restrict_iff' Hhat.isOpen.measurableSet.compl).mp (hh_off ())
    have _ : SigmaFinite (μ₀.restrict (H : Set G₀)) := hH_sc.sigmaFinite_restrict
    have _ : SigmaFinite ((plancherelMeasure μ₀).restrict (Hhat : Set (PontryaginDual G₀))) :=
      hHhat_sc.sigmaFinite_restrict
    obtain ⟨K, hKc, hKcov⟩ := hH_sc
    obtain ⟨L, hLc, hLcov⟩ := hHhat_sc
    have hchar_meas : AEStronglyMeasurable
        (fun p : PontryaginDual G₀ × G₀ ↦ star (p.1 p.2 : ℂ))
        (((plancherelMeasure μ₀).restrict (Hhat : Set (PontryaginDual G₀))).prod
          (μ₀.restrict (H : Set G₀))) :=
      aestronglyMeasurable_prod_of_continuous_of_exhaustion hLc
        (by simpa [hLcov] using ae_restrict_mem Hhat.isOpen.measurableSet) hKc
        (by simpa [hKcov] using ae_restrict_mem H.isOpen.measurableSet)
        (continuous_star.comp (continuous_subtype_val.comp (continuous_eval (F := G₀ →ₜ* Circle))))
    have hprod_int : Integrable (Function.uncurry fun (χ : PontryaginDual G₀) (x : G₀) ↦
        l1FourierTransform μ₀ h χ * (f x * star (χ x : ℂ)))
        (((plancherelMeasure μ₀).restrict (Hhat : Set (PontryaginDual G₀))).prod
          (μ₀.restrict (H : Set G₀))) :=
      (hh_hat_int.norm.integrableOn.mul_prod hf_int.norm.integrableOn).mono'
        ((hh_hat_int.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          ((hf_int.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul hchar_meas))
        (.of_forall fun p ↦ by
          change ‖l1FourierTransform μ₀ h p.1 * (f p.2 * star (p.1 p.2 : ℂ))‖ ≤
            ‖l1FourierTransform μ₀ h p.1‖ * ‖f p.2‖
          rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, mul_one])
    have hL1 : (∫ χ : PontryaginDual G₀,
        l1FourierTransform μ₀ h χ * l1FourierTransform μ₀ f χ ∂(plancherelMeasure μ₀)) =
        ∫ χ in (Hhat : Set (PontryaginDual G₀)), ∫ x in (H : Set G₀),
          l1FourierTransform μ₀ h χ * (f x * star (χ x : ℂ)) ∂μ₀ ∂(plancherelMeasure μ₀) := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
        (hh_ae.mono fun χ hχ hn ↦ by rw [hχ hn, zero_mul])]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      dsimp only
      rw [l1FourierTransform_def, integral_const_mul]
      congr 1
      exact (setIntegral_eq_integral_of_ae_compl_eq_zero (hf_ae.mono fun x hx hn ↦ by
        rw [hx hn, zero_mul])).symm
    have hR1 : (∫ x : G₀, f x * h x⁻¹ ∂μ₀) =
        ∫ x in (H : Set G₀), ∫ χ in (Hhat : Set (PontryaginDual G₀)),
          l1FourierTransform μ₀ h χ * (f x * star (χ x : ℂ)) ∂(plancherelMeasure μ₀) ∂μ₀ := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
        (hf_ae.mono fun x hx hn ↦ by rw [hx hn, zero_mul])]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hinner : (∫ χ in (Hhat : Set (PontryaginDual G₀)),
          l1FourierTransform μ₀ h χ * (f x * star (χ x : ℂ)) ∂(plancherelMeasure μ₀)) =
          f x * l1InverseFourierTransform (plancherelMeasure μ₀) (l1FourierTransform μ₀ h) x⁻¹ := by
        have htot : (∫ χ in (Hhat : Set (PontryaginDual G₀)),
            l1FourierTransform μ₀ h χ * (f x * star (χ x : ℂ)) ∂(plancherelMeasure μ₀)) =
            ∫ χ : PontryaginDual G₀,
              l1FourierTransform μ₀ h χ * (f x * star (χ x : ℂ)) ∂(plancherelMeasure μ₀) :=
          setIntegral_eq_integral_of_ae_compl_eq_zero
            (hh_ae.mono fun χ hχ hn ↦ by rw [hχ hn, zero_mul])
        rw [htot, l1InverseFourierTransform_def, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun χ ↦ ?_)
        dsimp only
        rw [map_inv, Circle.coe_inv_eq_conj, ← RCLike.star_def]
        ring
      have hself_inv : (h x⁻¹ : ℂ) =
          l1InverseFourierTransform (plancherelMeasure μ₀) (l1FourierTransform μ₀ h) x⁻¹ :=
        PontryaginDual.selfConv_eq_l1InverseFourierTransform μ₀ k x⁻¹
      rw [hinner, ← hself_inv]
    rw [hL1, hR1, integral_integral_swap hprod_int]
  have h2 : (∫ x : G₀, f x * h x⁻¹ ∂μ₀) =
      ∑ i ∈ s, c i * ∫ χ : PontryaginDual G₀, l1FourierTransform μ₀ h χ ∂(σ i).toMeasure := by
    have hfun : (fun x : G₀ ↦ f x * h x⁻¹) =
        fun x : G₀ ↦
          ∑ i ∈ s, c i * ((∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure) * h x⁻¹) := by
      ext x
      rw [hf_rep x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfun, integral_finset_sum s fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      let Kh : Set G₀ := (tsupport (h : G₀ → ℂ))⁻¹
      have hKh_comp : IsCompact Kh := h.hasCompactSupport.inv
      have hKh_meas : MeasurableSet Kh := hKh_comp.isClosed.measurableSet
      have _ : IsFiniteMeasure (μ₀.restrict Kh) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hKh_comp.measure_lt_top⟩
      have hex_L : ∀ n : ℕ, ∃ L : Set (PontryaginDual G₀), IsCompact L ∧
          (σ i).toMeasure (univ \ L) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n ↦ by
        rcases eq_zero_or_pos ((σ i).toMeasure univ) with h0 | hpos
        · exact ⟨∅, isCompact_empty, by simp [h0]⟩
        · have hinner := (hσ_reg i).innerRegular.measure_eq_iSup MeasurableSet.univ
          have heps : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
            ENNReal.ofReal_pos.mpr (by positivity)
          have hlt : (σ i).toMeasure univ - ENNReal.ofReal ((1 / 2 : ℝ) ^ n) <
              ⨆ (K ⊆ univ) (_ : IsCompact K), (σ i).toMeasure K := by
            rw [← hinner]
            exact ENNReal.sub_lt_self (measure_ne_top _ _) hpos.ne' heps.ne'
          obtain ⟨L, hlt₁⟩ := lt_iSup_iff.mp hlt
          obtain ⟨_, hlt₂⟩ := lt_iSup_iff.mp hlt₁
          obtain ⟨hL_comp, hL_gt'⟩ := lt_iSup_iff.mp hlt₂
          refine ⟨L, hL_comp, ?_⟩
          rw [measure_sdiff (subset_univ L) hL_comp.isClosed.nullMeasurableSet
            hL_comp.measure_lt_top.ne]
          exact tsub_le_iff_right.mpr
            ((tsub_le_iff_right.mp (le_of_lt hL_gt')).trans (by rw [add_comm]))
      choose L_seq hL_comp hL_diff using hex_L
      let L_acc : ℕ → Set (PontryaginDual G₀) := fun n ↦ ⋃ j ∈ Finset.range (n + 1), L_seq j
      have hL_acc_comp : ∀ n : ℕ, IsCompact (L_acc n) := fun n ↦
        Finset.isCompact_biUnion _ fun j _ ↦ hL_comp j
      have hL_cov : ∀ᵐ χ ∂(σ i).toMeasure, χ ∈ ⋃ n : ℕ, L_acc n := by
        rw [ae_iff]
        refine le_antisymm ?_ bot_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (NNReal.coe_pos.mpr hε)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have hsub : L_seq n ⊆ ⋃ m : ℕ, L_acc m := subset_iUnion_of_subset n (fun χ hχ ↦ by
          simp only [L_acc, mem_iUnion]
          exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hχ⟩)
        calc (σ i).toMeasure {χ | χ ∉ ⋃ m : ℕ, L_acc m}
            = (σ i).toMeasure (univ \ ⋃ m : ℕ, L_acc m) := by
              congr 1; ext χ; simp
          _ ≤ (σ i).toMeasure (univ \ L_seq n) := measure_mono (sdiff_subset_sdiff_right hsub)
          _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := hL_diff n
          _ ≤ (ε : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (le_of_lt hn)
          _ = 0 + (ε : ℝ≥0∞) := (zero_add _).symm
      have hchar_meas_i : AEStronglyMeasurable
          (fun p : G₀ × PontryaginDual G₀ ↦ (p.2 p.1 : ℂ))
          ((μ₀.restrict Kh).prod (σ i).toMeasure) :=
        aestronglyMeasurable_prod_of_continuous_of_exhaustion (fun _ ↦ hKh_comp)
          (by simpa using ae_restrict_mem hKh_meas) hL_acc_comp hL_cov
          ((continuous_subtype_val.comp (continuous_eval (F := G₀ →ₜ* Circle))).comp
            continuous_swap)
      have hh_inv_int : Integrable (fun x : G₀ ↦ ‖h x⁻¹‖) μ₀ :=
        (h.continuous.comp continuous_inv).norm.integrable_of_hasCompactSupport
          (h.hasCompactSupport.comp_homeomorph (Homeomorph.inv G₀)).norm
      have hprod_i : Integrable (Function.uncurry fun (x : G₀) (χ : PontryaginDual G₀) ↦
          (χ x : ℂ) * h x⁻¹) ((μ₀.restrict Kh).prod (σ i).toMeasure) := by
        have hdom := (hh_inv_int.integrableOn (s := Kh)).mul_prod
          (integrable_const (1 : ℝ) (μ := (σ i).toMeasure))
        have hm2_base : AEStronglyMeasurable (fun x : G₀ ↦ h x⁻¹) (μ₀.restrict Kh) :=
          (h.continuous.comp continuous_inv).aestronglyMeasurable.restrict
        have hm2 : AEStronglyMeasurable (fun p : G₀ × PontryaginDual G₀ ↦ h p.1⁻¹)
            ((μ₀.restrict Kh).prod (σ i).toMeasure) :=
          hm2_base.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        refine hdom.mono' (hchar_meas_i.mul hm2) (.of_forall fun p ↦ ?_)
        change ‖(p.2 p.1 : ℂ) * h p.1⁻¹‖ ≤ ‖h p.1⁻¹‖ * 1
        rw [norm_mul, Circle.norm_coe, one_mul, mul_one]
      have hh_off_Kh : ∀ x ∉ Kh, h x⁻¹ = 0 := fun x hx ↦ by
        have hnot : x⁻¹ ∉ tsupport (h : G₀ → ℂ) := fun hm ↦
          hx (Set.mem_inv.mpr (by simpa only [inv_inv] using hm))
        exact image_eq_zero_of_notMem_tsupport hnot
      have hrew_i :
          (∫ x : G₀, (∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure) * h x⁻¹ ∂μ₀) =
            ∫ x in Kh, ∫ χ : PontryaginDual G₀, (χ x : ℂ) * h x⁻¹ ∂(σ i).toMeasure ∂μ₀ := by
        rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
          (.of_forall fun x hx ↦ by rw [hh_off_Kh x hx, mul_zero])]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [integral_mul_const]
      rw [hrew_i, integral_integral_swap hprod_i]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      dsimp only
      rw [l1FourierTransform_def]
      have htot_Kh : (∫ x in Kh, (χ x : ℂ) * h x⁻¹ ∂μ₀) =
          ∫ x : G₀, (χ x : ℂ) * h x⁻¹ ∂μ₀ :=
        setIntegral_eq_integral_of_ae_compl_eq_zero
          (.of_forall fun x hx ↦ by rw [hh_off_Kh x hx, mul_zero])
      rw [htot_Kh]
      have hinv := MeasureTheory.integral_inv_eq_self (fun x : G₀ ↦ h x * star (χ x : ℂ)) μ₀
      rw [← hinv]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_inv χ, Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star, mul_comm]
    · have hh_inv_int : Integrable (fun x : G₀ ↦ h x⁻¹) μ₀ :=
        (h.continuous.comp continuous_inv).integrable_of_hasCompactSupport
          (h.hasCompactSupport.comp_homeomorph (Homeomorph.inv G₀))
      refine (hh_inv_int.norm.const_mul (‖c i‖ * (σ i).toMeasure.real Set.univ)).mono' ?_ ?_
      · have hcont_i : Continuous fun x : G₀ ↦
            c i * ((∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure) * h x⁻¹) :=
          continuous_const.mul
            ((continuous_integral_pontryaginDual (σ i) (hσ_reg i)).mul
              (h.continuous.comp continuous_inv))
        exact hcont_i.aestronglyMeasurable
      · refine .of_forall fun x ↦ ?_
        rw [norm_mul, norm_mul]
        have hbn : ‖∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure‖ ≤
            (σ i).toMeasure.real Set.univ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          simp [Circle.norm_coe, integral_const, smul_eq_mul, mul_one]
        calc ‖c i‖ * (‖∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure‖ * ‖h x⁻¹‖)
            ≤ ‖c i‖ * ((σ i).toMeasure.real Set.univ * ‖h x⁻¹‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbn (norm_nonneg _))
                (norm_nonneg _)
          _ = ‖c i‖ * (σ i).toMeasure.real Set.univ * ‖h x⁻¹‖ := by ring
  exact h1.trans h2

/-- **Integrability of $\hat{f}$ for every $f \in V^1(G_0)$**: if $f$ lies in the
complex span of continuous functions of positive type and $f \in L^1(G_0, \mu_0)$, then its
Fourier transform `l1FourierTransform μ₀ f` lies in $L^1(\widehat{G_0}, \widehat{\mu_0})$. -/
theorem integrable_l1FourierTransform_of_mem_positiveTypeL1 (μ₀ : Measure G₀)
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]
    [μ₀.IsHaarMeasure] [μ₀.Regular] {f : G₀ → ℂ}
    (hf : f ∈ positiveTypeL1Submodule G₀ μ₀) :
    Integrable (l1FourierTransform μ₀ f) (dualHaarMeasure μ₀) := by
  obtain ⟨hf_span, hf_int⟩ := hf
  obtain ⟨s, c, φ, rfl⟩ := Submodule.mem_span_set'.mp hf_span
  choose σ hσ_ex _ using fun i : Fin s ↦
    PontryaginDual.existsUnique_innerRegular_bochnerMeasure (φ i).2.1 (φ i).2.2
  have hf_rep : ∀ x : G₀, (∑ i : Fin s, c i • (φ i : G₀ → ℂ)) x =
      ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀, (χ x : ℂ) ∂(σ i).toMeasure := by
    intro x
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, ← (hσ_ex i).2 x]
  let C_f : ℝ := ∑ i : Fin s, ‖c i‖ * (σ i).toMeasure.real Set.univ
  have hCf_nonneg : 0 ≤ C_f := Finset.sum_nonneg fun i _ ↦ by positivity
  let fhat : PontryaginDual G₀ → ℂ := l1FourierTransform μ₀ (∑ i : Fin s, c i • (φ i : G₀ → ℂ))
  have hfhat_cont : Continuous fhat := PontryaginDual.continuous_l1FourierTransform hf_int
  have hdual_weighted : ∀ (k₀ : C_c(G₀, ℂ)) (g : C₀(PontryaginDual G₀, ℂ)),
      ∫ χ : PontryaginDual G₀,
          ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ
            ∂(plancherelMeasure μ₀) =
        ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
          ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure := by
    intro k₀ g
    have hk₀2 := PontryaginDual.integrable_norm_sq_l1FourierTransform μ₀ k₀
    have hk₀_cont : Continuous fun χ : PontryaginDual G₀ ↦ ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 :=
      ((PontryaginDual.continuous_l1FourierTransform
        (k₀.continuous.integrable_of_hasCompactSupport k₀.hasCompactSupport)).norm).pow 2
    have hg_mem_cl : g ∈
        (NonUnitalStarAlgebra.adjoin ℂ
          (Set.range (l1FourierTransformC0 μ₀))).topologicalClosure := by
      rw [fourierTransformC0_adjoin_topologicalClosure_eq_top μ₀]; trivial
    change g ∈ closure _ at hg_mem_cl
    rw [Metric.mem_closure_iff] at hg_mem_cl
    have hadj_eq : ∀ a : C_c(G₀, ℂ),
        ∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) * fhat χ ∂(plancherelMeasure μ₀) =
          ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure := by
      intro a
      have hconv := integral_l1FourierTransform_selfConv_mul_eq μ₀ hf_int Finset.univ c σ
        (fun i ↦ (hσ_ex i).1) hf_rep (ccConv μ₀ k₀ a)
      have hnorm_prod : ∀ χ : PontryaginDual G₀,
          ((‖l1FourierTransform μ₀ (ccConv μ₀ k₀ a) χ‖ ^ 2 : ℝ) : ℂ) =
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) := fun χ ↦ by
        rw [l1FourierTransform_ccConv μ₀ k₀ a χ, norm_mul, mul_pow, Complex.ofReal_mul]
        congr 1
        exact Complex.ofReal_pow _ 2
      simp_rw [hnorm_prod] at hconv
      exact hconv
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let Bf : ℝ := (∫ x : G₀, ‖(∑ i : Fin s, c i • (φ i : G₀ → ℂ)) x‖ ∂μ₀) + 1
    have hBf_pos : 0 < Bf :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
    let Ik : ℝ := (∫ χ : PontryaginDual G₀, ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2
      ∂(plancherelMeasure μ₀)) + 1
    have hIk_pos : 0 < Ik :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) one_pos
    let Sk : ℝ := (∑ i : Fin s, ‖c i‖ * ∫ χ : PontryaginDual G₀,
      ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure) + 1
    have hSk_pos : 0 < Sk := by
      refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ ?_) one_pos
      exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    let Bg : ℝ := 2 * ‖g‖ + 2
    have hBg_pos : 0 < Bg := by positivity
    let δ : ℝ := min 1 (ε / (2 * Bg * (Ik * Bf + Sk)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨g_n, hg_n_mem, hg_n_dist⟩ := hg_mem_cl δ hδ_pos
    obtain ⟨a, rfl⟩ := exists_cc_eq_of_mem_adjoin μ₀ hg_n_mem
    have hdiff_pt : ∀ χ : PontryaginDual G₀,
        ‖(‖g χ‖ ^ 2 : ℝ) - ‖l1FourierTransform μ₀ a χ‖ ^ 2‖ ≤ Bg * δ := fun χ ↦ by
      have h1 : ‖g χ - l1FourierTransform μ₀ a χ‖ ≤ δ := by
        calc ‖g χ - l1FourierTransform μ₀ a χ‖
            = ‖(g - l1FourierTransformC0 μ₀ a) χ‖ := by
              rw [FunLike.coe_sub, Pi.sub_apply, l1FourierTransformC0_apply]
          _ ≤ ‖g - l1FourierTransformC0 μ₀ a‖ := (g - l1FourierTransformC0 μ₀ a).norm_coe_le_norm χ
          _ = dist g (l1FourierTransformC0 μ₀ a) := (dist_eq_norm _ _).symm
          _ ≤ δ := hg_n_dist.le
      have h2 : ‖l1FourierTransform μ₀ a χ‖ ≤ ‖g‖ + 1 := by
        have htri := norm_sub_norm_le (l1FourierTransform μ₀ a χ) (g χ)
        have hrev : ‖l1FourierTransform μ₀ a χ - g χ‖ ≤ δ := by rwa [norm_sub_rev]
        have hg_le : ‖g χ‖ ≤ ‖g‖ := g.norm_coe_le_norm χ
        linarith [min_le_left 1 (ε / (2 * Bg * (Ik * Bf + Sk)))]
      have hsum_le : ‖g χ‖ + ‖l1FourierTransform μ₀ a χ‖ ≤ Bg := by
        have hg_le : ‖g χ‖ ≤ ‖g‖ := g.norm_coe_le_norm χ
        dsimp only [Bg]; linarith
      rw [Real.norm_eq_abs, abs_le]
      have hsq_diff : ‖g χ‖ ^ 2 - ‖l1FourierTransform μ₀ a χ‖ ^ 2 =
          (‖g χ‖ + ‖l1FourierTransform μ₀ a χ‖) * (‖g χ‖ - ‖l1FourierTransform μ₀ a χ‖) := by ring
      have habs_sub : |‖g χ‖ - ‖l1FourierTransform μ₀ a χ‖| ≤ δ :=
        (abs_norm_sub_norm_le _ _).trans h1
      rw [abs_le] at habs_sub
      constructor
      · rw [hsq_diff]
        nlinarith [norm_nonneg (g χ), norm_nonneg (l1FourierTransform μ₀ a χ), hsum_le, habs_sub.1]
      · rw [hsq_diff]
        nlinarith [norm_nonneg (g χ), norm_nonneg (l1FourierTransform μ₀ a χ), hsum_le, habs_sub.2]
    have hint_g : Integrable (fun χ : PontryaginDual G₀ ↦
        ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ)
        (plancherelMeasure μ₀) := by
      have hdom := hk₀2.const_mul (‖g‖ ^ 2 * Bf)
      have hm : Continuous fun χ : PontryaginDual G₀ ↦
          ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ :=
        ((Complex.continuous_ofReal.comp hk₀_cont).mul
          ((Complex.continuous_ofReal.comp g.continuous.norm).pow 2)).mul hfhat_cont
      refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun χ ↦ ?_)
      simp only [norm_mul, norm_pow, Complex.norm_real, norm_norm]
      have hg_sq : ‖g χ‖ ^ 2 ≤ ‖g‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm χ) 2
      have hf_le : ‖fhat χ‖ ≤ Bf :=
        (PontryaginDual.norm_l1FourierTransform_le μ₀ _ χ).trans
          (le_add_of_nonneg_right zero_le_one)
      calc ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * ‖g χ‖ ^ 2 * ‖fhat χ‖
          = ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * (‖g χ‖ ^ 2 * ‖fhat χ‖) := mul_assoc _ _ _
        _ ≤ ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * (‖g‖ ^ 2 * Bf) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hg_sq hf_le (norm_nonneg _) (sq_nonneg _))
              (sq_nonneg _)
        _ = ‖g‖ ^ 2 * Bf * ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 := by ring
    have hint_a : Integrable (fun χ : PontryaginDual G₀ ↦
        ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
          (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) * fhat χ)
        (plancherelMeasure μ₀) := by
      have hdom := hk₀2.const_mul ((‖g‖ + 1) ^ 2 * Bf)
      have ha_cont := PontryaginDual.continuous_l1FourierTransform
        (a.continuous.integrable_of_hasCompactSupport (μ := μ₀) a.hasCompactSupport)
      have hm : Continuous fun χ : PontryaginDual G₀ ↦
          ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
            (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) * fhat χ :=
        ((Complex.continuous_ofReal.comp hk₀_cont).mul
          ((Complex.continuous_ofReal.comp ha_cont.norm).pow 2)).mul hfhat_cont
      refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun χ ↦ ?_)
      simp only [norm_mul, norm_pow, Complex.norm_real, norm_norm]
      have ha_le : ‖l1FourierTransform μ₀ a χ‖ ≤ ‖g‖ + 1 := by
        have htri := norm_sub_norm_le (l1FourierTransform μ₀ a χ) (g χ)
        have hrev : ‖l1FourierTransform μ₀ a χ - g χ‖ ≤ δ := by
          rw [norm_sub_rev]
          calc ‖g χ - l1FourierTransform μ₀ a χ‖
              = ‖(g - l1FourierTransformC0 μ₀ a) χ‖ := by
                rw [FunLike.coe_sub, Pi.sub_apply, l1FourierTransformC0_apply]
            _ ≤ ‖g - l1FourierTransformC0 μ₀ a‖ :=
                (g - l1FourierTransformC0 μ₀ a).norm_coe_le_norm χ
            _ = dist g (l1FourierTransformC0 μ₀ a) := (dist_eq_norm _ _).symm
            _ ≤ δ := hg_n_dist.le
        have hg_le : ‖g χ‖ ≤ ‖g‖ := g.norm_coe_le_norm χ
        linarith [min_le_left 1 (ε / (2 * Bg * (Ik * Bf + Sk)))]
      have ha_sq : ‖l1FourierTransform μ₀ a χ‖ ^ 2 ≤ (‖g‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ha_le 2
      have hf_le : ‖fhat χ‖ ≤ Bf :=
        (PontryaginDual.norm_l1FourierTransform_le μ₀ _ χ).trans
          (le_add_of_nonneg_right zero_le_one)
      calc ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * ‖l1FourierTransform μ₀ a χ‖ ^ 2 * ‖fhat χ‖
          = ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 * ‖fhat χ‖) := mul_assoc _ _ _
        _ ≤ ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * ((‖g‖ + 1) ^ 2 * Bf) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha_sq hf_le (norm_nonneg _) (sq_nonneg _))
              (sq_nonneg _)
        _ = (‖g‖ + 1) ^ 2 * Bf * ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 := by ring
    have hlhs_dist :
        ‖(∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ
              ∂(plancherelMeasure μ₀)) -
          ∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) * fhat χ ∂(plancherelMeasure μ₀)‖ ≤
          Bg * δ * Ik * Bf := by
      rw [← integral_sub hint_g hint_a]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hint_g.sub hint_a).norm
        (hk₀2.const_mul (Bg * δ * Bf)) fun χ ↦ ?_).trans ?_
      · dsimp only [Pi.sub_apply]
        have hfac : ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ -
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) * fhat χ =
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (((‖g χ‖ ^ 2 - ‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℝ) : ℂ) * fhat χ) := by
          push_cast; ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
        have hf_le : ‖fhat χ‖ ≤ Bf :=
          (PontryaginDual.norm_l1FourierTransform_le μ₀ _ χ).trans
            (le_add_of_nonneg_right zero_le_one)
        calc ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 *
              (‖‖g χ‖ ^ 2 - ‖l1FourierTransform μ₀ a χ‖ ^ 2‖ * ‖fhat χ‖)
            ≤ ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * (Bg * δ * Bf) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hdiff_pt χ) hf_le (norm_nonneg _) (by positivity)) (sq_nonneg _)
          _ = Bg * δ * Bf * ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 := by ring
      · rw [integral_const_mul]
        have hIk_le : ∫ χ : PontryaginDual G₀, ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2
            ∂(plancherelMeasure μ₀) ≤ Ik := le_add_of_nonneg_right zero_le_one
        calc Bg * δ * Bf * ∫ χ : PontryaginDual G₀, ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2
              ∂(plancherelMeasure μ₀)
            ≤ Bg * δ * Bf * Ik := mul_le_mul_of_nonneg_left hIk_le (by positivity)
          _ = Bg * δ * Ik * Bf := by ring
    have hrhs_dist :
        ‖(∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure) -
          ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure‖ ≤
          Bg * δ * Sk := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s)),
          ‖c i * (∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure) -
            c i * (∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure)‖ ≤
            Bg * δ * (‖c i‖ * ∫ χ : PontryaginDual G₀,
              ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure) := by
        intro i _
        rw [← mul_sub, norm_mul]
        have hk₀_bdd : Integrable (fun χ : PontryaginDual G₀ ↦ ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2)
            (σ i).toMeasure :=
          Integrable.of_bound hk₀_cont.aestronglyMeasurable ((∫ x : G₀, ‖k₀ x‖ ∂μ₀) ^ 2)
            (.of_forall fun χ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (PontryaginDual.norm_l1FourierTransform_le μ₀ k₀ χ) 2)
        have hi1 : Integrable (fun χ : PontryaginDual G₀ ↦
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ)) (σ i).toMeasure := by
          refine (hk₀_bdd.const_mul (‖g‖ ^ 2)).mono' ?_ (.of_forall fun χ ↦ ?_)
          · exact (by fun_prop : Continuous fun χ : PontryaginDual G₀ ↦
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ)).aestronglyMeasurable
          · simp only [norm_mul, norm_pow, Complex.norm_real, norm_norm]
            have hg_sq : ‖g χ‖ ^ 2 ≤ ‖g‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm χ) 2
            nlinarith [sq_nonneg (‖l1FourierTransform μ₀ k₀ χ‖)]
        have hi2 : Integrable (fun χ : PontryaginDual G₀ ↦
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
              (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ)) (σ i).toMeasure := by
          have ha_cont := PontryaginDual.continuous_l1FourierTransform
            (a.continuous.integrable_of_hasCompactSupport (μ := μ₀) a.hasCompactSupport)
          refine (hk₀_bdd.const_mul ((∫ x : G₀, ‖a x‖ ∂μ₀) ^ 2)).mono' ?_ (.of_forall fun χ ↦ ?_)
          · exact (by fun_prop : Continuous fun χ : PontryaginDual G₀ ↦
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ)).aestronglyMeasurable
          · simp only [norm_mul, norm_pow, Complex.norm_real, norm_norm]
            have ha_sq : ‖l1FourierTransform μ₀ a χ‖ ^ 2 ≤ (∫ x : G₀, ‖a x‖ ∂μ₀) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _)
                (PontryaginDual.norm_l1FourierTransform_le μ₀ a χ) 2
            nlinarith [sq_nonneg (‖l1FourierTransform μ₀ k₀ χ‖)]
        rw [← integral_sub hi1 hi2]
        have hsub_le : ‖∫ χ : PontryaginDual G₀,
            (((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) -
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ)) ∂(σ i).toMeasure‖ ≤
            Bg * δ * ∫ χ : PontryaginDual G₀,
              ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine (integral_mono (hi1.sub hi2).norm (hk₀_bdd.const_mul (Bg * δ)) fun χ ↦ ?_).trans ?_
          · dsimp only [Pi.sub_apply]
            have hfac : ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) -
                ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                  (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) =
                ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                  (((‖g χ‖ ^ 2 - ‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℝ) : ℂ)) := by
              push_cast; ring
            rw [hfac, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg _)]
            calc ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * ‖‖g χ‖ ^ 2 - ‖l1FourierTransform μ₀ a χ‖ ^ 2‖
                ≤ ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 * (Bg * δ) :=
                  mul_le_mul_of_nonneg_left (hdiff_pt χ) (sq_nonneg _)
              _ = Bg * δ * ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 := by ring
          · rw [integral_const_mul]
        calc ‖c i‖ * ‖∫ χ : PontryaginDual G₀, _ ∂(σ i).toMeasure‖
            ≤ ‖c i‖ * (Bg * δ * ∫ χ : PontryaginDual G₀,
                ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure) :=
              mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _)
          _ = Bg * δ * (‖c i‖ * ∫ χ : PontryaginDual G₀,
                ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure) := by ring
      calc ∑ i : Fin s, ‖c i * _ - c i * _‖
          ≤ ∑ i : Fin s, Bg * δ * (‖c i‖ * ∫ χ : PontryaginDual G₀,
              ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure) :=
            Finset.sum_le_sum hterm
        _ = Bg * δ * ∑ i : Fin s, ‖c i‖ * ∫ χ : PontryaginDual G₀,
              ‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 ∂(σ i).toMeasure := by
            rw [← Finset.mul_sum]
        _ ≤ Bg * δ * Sk :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    rw [dist_eq_norm]
    calc ‖(∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ
              ∂(plancherelMeasure μ₀)) -
          ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
            ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure‖
        ≤ ‖(∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) * fhat χ
                ∂(plancherelMeasure μ₀)) -
            ∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) * fhat χ ∂(plancherelMeasure μ₀)‖ +
          ‖(∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) *
                (‖l1FourierTransform μ₀ a χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure) -
            ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ k₀ χ‖ ^ 2 : ℝ) : ℂ) * (‖g χ‖ ^ 2 : ℂ) ∂(σ i).toMeasure‖ := by
          rw [← hadj_eq a]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Bg * δ * Ik * Bf + Bg * δ * Sk := add_le_add hlhs_dist (by rwa [norm_sub_rev])
      _ = Bg * (Ik * Bf + Sk) * δ := by ring
      _ ≤ Bg * (Ik * Bf + Sk) * (ε / (2 * Bg * (Ik * Bf + Sk))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp [hBg_pos.ne', (show 0 < Ik * Bf + Sk by positivity).ne']
      _ ≤ ε := half_le_self hε.le
  have hcompact_bound : ∀ K : Set (PontryaginDual G₀), IsCompact K →
      ∫ χ in K, ‖fhat χ‖ ∂(plancherelMeasure μ₀) ≤ 4 * C_f := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [Measure.restrict_empty, integral_zero_measure]
      linarith
    obtain ⟨m, k, hk_pos⟩ :=
      PontryaginDual.exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μ₀ hK
    let W : PontryaginDual G₀ → ℝ := fun χ ↦ ∑ j : Fin m, ‖l1FourierTransform μ₀ (k j) χ‖ ^ 2
    have hW_cont : Continuous W :=
      continuous_finsetSum _ fun j _ ↦
        ((PontryaginDual.continuous_l1FourierTransform
          ((k j).continuous.integrable_of_hasCompactSupport
            (k j).hasCompactSupport)).norm).pow 2
    have hW_nonneg : ∀ χ, 0 ≤ W χ := fun χ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    obtain ⟨χ_min, hχ_min_mem, hχ_min_le⟩ := hK.exists_isMinOn hKne hW_cont.continuousOn
    let m_W : ℝ := W χ_min
    have hm_W_pos : 0 < m_W := hk_pos χ_min hχ_min_mem
    let F₁ : Set (PontryaginDual G₀) := {χ | W χ ≤ m_W / 2}
    have hF₁_closed : IsClosed F₁ := isClosed_le hW_cont continuous_const
    have hdisj₁ : Disjoint K F₁ := disjoint_left.mpr fun χ hχK hχF ↦ by
      have hle : m_W ≤ W χ := hχ_min_le hχK
      have hle2 : W χ ≤ m_W / 2 := hχF
      linarith
    obtain ⟨ρ, hρK, hρF₁, hρ_supp, hρ_range⟩ :=
      exists_continuous_one_zero_of_isCompact hK hF₁_closed hdisj₁
    let ρc : C_c(PontryaginDual G₀, ℝ) := ⟨ρ, hρ_supp⟩
    have hpart_bound : ∀ (isIm : Bool) (sgn : ℝ), |sgn| ≤ 1 →
        ∫ χ in K, max (sgn * if isIm then (fhat χ).im else (fhat χ).re) 0
          ∂(plancherelMeasure μ₀) ≤ C_f := by
      intro isIm sgn hsgn
      let h : PontryaginDual G₀ → ℝ := fun χ ↦ sgn * if isIm then (fhat χ).im else (fhat χ).re
      have hh_cont : Continuous h := continuous_const.mul
        (by cases isIm <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Complex.continuous_re.comp hfhat_cont
            · exact Complex.continuous_im.comp hfhat_cont)
      rw [le_iff_forall_pos_le_add]
      intro ε hε
      let δ₀ : ℝ := ε / (2 * ((plancherelMeasure μ₀).real K + 1))
      have hδ₀_pos : 0 < δ₀ := by positivity
      let u_fun : PontryaginDual G₀ → ℝ := fun χ ↦
        if W χ = 0 then 0 else ρc χ * (max (h χ) 0 / ((max (h χ) 0 + δ₀) * W χ))
      have hu_nonneg : ∀ χ, 0 ≤ u_fun χ := fun χ ↦ by
        dsimp only [u_fun]; split_ifs with h0
        · exact le_rfl
        · have hρ0 : 0 ≤ ρc χ := (hρ_range χ).1
          have hm0 : 0 ≤ max (h χ) 0 := le_max_right _ _
          have hW0 : 0 ≤ W χ := hW_nonneg χ
          positivity
      have hu_cont : Continuous u_fun := by
        rw [continuous_iff_continuousAt]
        intro χ₀
        by_cases hlt : W χ₀ < m_W / 2
        · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
          filter_upwards [(isOpen_lt hW_cont continuous_const).mem_nhds hlt] with χ hχ
          have hρ0 : ρc χ = 0 := hρF₁ (le_of_lt hχ)
          dsimp only [u_fun]; split_ifs <;> simp [hρ0]
        · have hWχ₀_pos : 0 < W χ₀ := by linarith
          have hon_cont : ContinuousOn (fun χ ↦
              ρc χ * (max (h χ) 0 / ((max (h χ) 0 + δ₀) * W χ))) {χ | 0 < W χ} := by
            refine ρc.continuous.continuousOn.mul
              ((hh_cont.max continuous_const).continuousOn.div ?_ fun χ hχ ↦ ?_)
            · exact (((hh_cont.max continuous_const).add continuous_const).mul
                hW_cont).continuousOn
            · have hWpos : 0 < W χ := hχ
              have hm0 : 0 ≤ max (h χ) 0 := le_max_right _ _
              positivity
          have hcongr : ∀ᶠ χ in 𝓝 χ₀,
              ρc χ * (max (h χ) 0 / ((max (h χ) 0 + δ₀) * W χ)) = u_fun χ := by
            filter_upwards [(isOpen_lt continuous_const hW_cont).mem_nhds hWχ₀_pos] with χ hχ
            have hWpos : 0 < W χ := hχ
            dsimp only [u_fun]
            split_ifs with h0
            · exact absurd h0 hWpos.ne'
            · rfl
          exact (hon_cont.continuousAt
            ((isOpen_lt continuous_const hW_cont).mem_nhds hWχ₀_pos)).congr hcongr
      have hu_supp : HasCompactSupport u_fun :=
        hρ_supp.mono' fun χ hχ ↦ subset_tsupport _ <| by
          intro hρ0
          apply hχ
          dsimp only [u_fun, ρc, CompactlySupportedContinuousMap.coe_mk]
          split_ifs <;> simp [hρ0]
      let v_fun : PontryaginDual G₀ → ℂ := fun χ ↦ ((Real.sqrt (u_fun χ) : ℝ) : ℂ)
      have hv_cont : Continuous v_fun :=
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hu_cont)
      have hv_supp : HasCompactSupport v_fun :=
        hu_supp.mono' fun χ hχ ↦ subset_tsupport _ <| by
          intro hu0
          apply hχ
          simp [v_fun, hu0]
      let v_c0 : C₀(PontryaginDual G₀, ℂ) :=
        { toFun := v_fun
          continuous_toFun := hv_cont
          zero_at_infty' := by
            rw [tendsto_nhds]
            intro U hU h0
            refine Filter.mem_of_superset
              (Filter.mem_cocompact.mpr ⟨tsupport v_fun, hv_supp, subset_rfl⟩) fun χ hχ ↦ ?_
            change v_fun χ ∈ U
            rw [image_eq_zero_of_notMem_tsupport hχ]
            exact h0 }
      have hv_sq : ∀ χ : PontryaginDual G₀, ‖v_c0 χ‖ ^ 2 = u_fun χ := fun χ ↦ by
        change ‖((Real.sqrt (u_fun χ) : ℝ) : ℂ)‖ ^ 2 = u_fun χ
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hu_nonneg χ)]
      have hWu_nonneg : ∀ χ, 0 ≤ W χ * u_fun χ := fun χ ↦ mul_nonneg (hW_nonneg χ) (hu_nonneg χ)
      have hWu_le_one : ∀ χ, W χ * u_fun χ ≤ 1 := fun χ ↦ by
        dsimp only [u_fun]; split_ifs with h0
        · simp
        · have hWpos : 0 < W χ := lt_of_le_of_ne (hW_nonneg χ) (Ne.symm h0)
          have hρ_le : ρc χ ≤ 1 := (hρ_range χ).2
          have hρ_nonneg : 0 ≤ ρc χ := (hρ_range χ).1
          have hm0 : 0 ≤ max (h χ) 0 := le_max_right _ _
          have hfrac : max (h χ) 0 / ((max (h χ) 0 + δ₀) * W χ) * W χ ≤ 1 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hWpos.ne', div_le_one (by positivity)]
            linarith
          calc W χ * (ρc χ * (max (h χ) 0 / ((max (h χ) 0 + δ₀) * W χ)))
              = ρc χ * (max (h χ) 0 / ((max (h χ) 0 + δ₀) * W χ) * W χ) := by ring
            _ ≤ 1 * 1 := mul_le_mul hρ_le hfrac (by positivity) zero_le_one
            _ = 1 := one_mul 1
      have hWu_h_nonneg : ∀ χ, 0 ≤ (W χ * u_fun χ) * h χ := fun χ ↦ by
        rcases le_or_gt (h χ) 0 with hle | hgt
        · have hm0 : max (h χ) 0 = 0 := max_eq_right hle
          have hu0 : u_fun χ = 0 := by dsimp only [u_fun]; split_ifs <;> simp [hm0]
          simp [hu0]
        · exact mul_nonneg (hWu_nonneg χ) hgt.le
      have hWu_supp : HasCompactSupport (fun χ ↦ W χ * u_fun χ) := hu_supp.mul_left
      have hWu_cont : Continuous (fun χ ↦ W χ * u_fun χ) := hW_cont.mul hu_cont
      have hsum_eq :
          (∫ χ : PontryaginDual G₀, ((W χ * u_fun χ : ℝ) : ℂ) * fhat χ
            ∂(plancherelMeasure μ₀)) =
          ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
            ((W χ * u_fun χ : ℝ) : ℂ) ∂(σ i).toMeasure := by
        have hv_sq_eq : (fun χ : PontryaginDual G₀ ↦ (‖v_c0 χ‖ ^ 2 : ℂ)) =
            fun χ ↦ ((u_fun χ : ℝ) : ℂ) := by
          ext χ
          rw [← Complex.ofReal_pow, hv_sq χ]
        have hv_sq_supp : HasCompactSupport fun χ : PontryaginDual G₀ ↦ (‖v_c0 χ‖ ^ 2 : ℂ) := by
          rw [hv_sq_eq]; exact hu_supp.comp_left Complex.ofReal_zero
        have hv_sq_cont : Continuous fun χ : PontryaginDual G₀ ↦ (‖v_c0 χ‖ ^ 2 : ℂ) := by
          rw [hv_sq_eq]; exact Complex.continuous_ofReal.comp hu_cont
        have hLHS_sum :
            (∫ χ : PontryaginDual G₀, ((W χ * u_fun χ : ℝ) : ℂ) * fhat χ
              ∂(plancherelMeasure μ₀)) =
            ∑ j : Fin m, ∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) * fhat χ
                ∂(plancherelMeasure μ₀) := by
          have hpt : (fun χ : PontryaginDual G₀ ↦ ((W χ * u_fun χ : ℝ) : ℂ) * fhat χ) =
              fun χ ↦ ∑ j : Fin m,
                ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) * fhat χ := by
            ext χ
            have hχ := congrFun hv_sq_eq χ
            dsimp only [W]
            rw [hχ]
            push_cast
            rw [Finset.sum_mul, Finset.sum_mul]
          rw [hpt, integral_finset_sum _ fun j _ ↦ ?_]
          have hj_supp : HasCompactSupport fun χ : PontryaginDual G₀ ↦
              ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) * fhat χ :=
            (hv_sq_supp.mul_left).mul_right
          have hj_cont : Continuous fun χ : PontryaginDual G₀ ↦
              ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) * fhat χ := by
            have hk_j : Continuous fun χ : PontryaginDual G₀ ↦
                ‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 :=
              ((PontryaginDual.continuous_l1FourierTransform
                ((k j).continuous.integrable_of_hasCompactSupport
                  (k j).hasCompactSupport)).norm).pow 2
            exact ((Complex.continuous_ofReal.comp hk_j).mul hv_sq_cont).mul hfhat_cont
          exact hj_cont.integrable_of_hasCompactSupport hj_supp
        have hRHS_sum :
            (∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
              ((W χ * u_fun χ : ℝ) : ℂ) ∂(σ i).toMeasure) =
            ∑ j : Fin m, ∑ i : Fin s, c i * ∫ χ : PontryaginDual G₀,
              ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ)
                ∂(σ i).toMeasure := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          have hpt : (fun χ : PontryaginDual G₀ ↦ ((W χ * u_fun χ : ℝ) : ℂ)) =
              fun χ ↦ ∑ j : Fin m,
                ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) := by
            ext χ
            have hχ := congrFun hv_sq_eq χ
            dsimp only [W]
            rw [hχ]
            push_cast
            rw [Finset.sum_mul]
          rw [hpt, integral_finset_sum _ fun j _ ↦ ?_]
          have hj_supp : HasCompactSupport fun χ : PontryaginDual G₀ ↦
              ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) :=
            hv_sq_supp.mul_left
          have hj_cont : Continuous fun χ : PontryaginDual G₀ ↦
              ((‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 : ℝ) : ℂ) * (‖v_c0 χ‖ ^ 2 : ℂ) := by
            have hk_j : Continuous fun χ : PontryaginDual G₀ ↦
                ‖l1FourierTransform μ₀ (k j) χ‖ ^ 2 :=
              ((PontryaginDual.continuous_l1FourierTransform
                ((k j).continuous.integrable_of_hasCompactSupport
                  (k j).hasCompactSupport)).norm).pow 2
            exact (Complex.continuous_ofReal.comp hk_j).mul hv_sq_cont
          exact hj_cont.integrable_of_hasCompactSupport hj_supp
        rw [hLHS_sum, hRHS_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hdual_weighted (k j) v_c0
      let I_val : ℂ := ∫ χ : PontryaginDual G₀,
        ((W χ * u_fun χ : ℝ) : ℂ) * fhat χ ∂(plancherelMeasure μ₀)
      have hI_norm : ‖I_val‖ ≤ C_f := by
        dsimp only [I_val]; rw [hsum_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_integral_le_integral_norm _).trans ?_
        have h1 : Integrable (fun _ : PontryaginDual G₀ ↦ (1 : ℝ)) (σ i).toMeasure :=
          integrable_const 1
        have h2 : Integrable (fun χ : PontryaginDual G₀ ↦ ‖((W χ * u_fun χ : ℝ) : ℂ)‖)
            (σ i).toMeasure :=
          (Complex.continuous_ofReal.comp hWu_cont).norm.integrable_of_hasCompactSupport
            (hWu_supp.comp_left Complex.ofReal_zero).norm
        refine (integral_mono h2 h1 fun χ ↦ ?_).trans ?_
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWu_nonneg χ)]
          exact hWu_le_one χ
        · simp [integral_const, smul_eq_mul, mul_one]
      have hWu_h_int : Integrable (fun χ : PontryaginDual G₀ ↦ (W χ * u_fun χ) * h χ)
          (plancherelMeasure μ₀) :=
        (hWu_cont.mul hh_cont).integrable_of_hasCompactSupport hWu_supp.mul_right
      have hreal_int_le :
          ∫ χ : PontryaginDual G₀, (W χ * u_fun χ) * h χ ∂(plancherelMeasure μ₀) ≤ C_f := by
        have hWu_fhat_int : Integrable
            (fun χ : PontryaginDual G₀ ↦ ((W χ * u_fun χ : ℝ) : ℂ) * fhat χ)
            (plancherelMeasure μ₀) :=
          ((Complex.continuous_ofReal.comp hWu_cont).mul hfhat_cont).integrable_of_hasCompactSupport
            ((hWu_supp.comp_left Complex.ofReal_zero).mul_right)
        have hval_eq :
            (∫ χ : PontryaginDual G₀, (W χ * u_fun χ) * h χ ∂(plancherelMeasure μ₀)) =
              sgn * if isIm then I_val.im else I_val.re := by
          have hlin : (fun χ : PontryaginDual G₀ ↦ (W χ * u_fun χ) * h χ) =
              fun χ ↦ sgn * ((W χ * u_fun χ) * if isIm then (fhat χ).im else (fhat χ).re) := by
            ext χ; dsimp only [h]; ring
          rw [hlin, integral_const_mul]
          congr 1
          cases isIm <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hre := Complex.reCLM.integral_comp_comm hWu_fhat_int
            simpa [I_val] using hre
          · have him := Complex.imCLM.integral_comp_comm hWu_fhat_int
            simpa [I_val] using him
        rw [hval_eq]
        have hcomp_le : |if isIm then I_val.im else I_val.re| ≤ ‖I_val‖ := by
          cases isIm <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact Complex.abs_re_le_norm I_val
          · exact Complex.abs_im_le_norm I_val
        calc sgn * (if isIm then I_val.im else I_val.re)
            ≤ |sgn * (if isIm then I_val.im else I_val.re)| := le_abs_self _
          _ = |sgn| * |if isIm then I_val.im else I_val.re| := abs_mul _ _
          _ ≤ 1 * ‖I_val‖ :=
              mul_le_mul hsgn hcomp_le (abs_nonneg _) zero_le_one
          _ ≤ C_f := by linarith
      have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
      have hK_pt : ∀ χ ∈ K, max (h χ) 0 - δ₀ ≤ (W χ * u_fun χ) * h χ := fun χ hχK ↦ by
        have hWpos : 0 < W χ := hk_pos χ hχK
        have hρ1 : ρc χ = 1 := hρK hχK
        have hWu_eq : W χ * u_fun χ = max (h χ) 0 / (max (h χ) 0 + δ₀) := by
          dsimp only [u_fun]
          split_ifs with h0
          · exact absurd h0 hWpos.ne'
          · rw [hρ1, one_mul]
            field_simp [hWpos.ne']
        rcases le_or_gt (h χ) 0 with hle | hgt
        · have hm0 : max (h χ) 0 = 0 := max_eq_right hle
          have hu0 : u_fun χ = 0 := by dsimp only [u_fun]; split_ifs <;> simp [hm0]
          simp only [hm0, zero_sub, hu0, mul_zero, zero_mul]
          linarith
        · have hm_eq : max (h χ) 0 = h χ := max_eq_left hgt.le
          rw [hWu_eq, hm_eq]
          have hdiff : h χ - δ₀ ≤ h χ / (h χ + δ₀) * h χ := by
            rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
            have hid : h χ - h χ / (h χ + δ₀) * h χ = δ₀ * (h χ / (h χ + δ₀)) := by
              field_simp [(by positivity : h χ + δ₀ ≠ 0)]; ring
            rw [hid]
            have hfrac_le : h χ / (h χ + δ₀) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            nlinarith
          exact hdiff
      have hint_K_sub :
          ∫ χ in K, (max (h χ) 0 - δ₀) ∂(plancherelMeasure μ₀) ≤
            ∫ χ in K, (W χ * u_fun χ) * h χ ∂(plancherelMeasure μ₀) :=
        setIntegral_mono_on
          (ContinuousOn.integrableOn_compact hK
            ((hh_cont.max continuous_const).sub continuous_const).continuousOn)
          hWu_h_int.integrableOn hK_meas hK_pt
      have hint_K_le_tot :
          ∫ χ in K, (W χ * u_fun χ) * h χ ∂(plancherelMeasure μ₀) ≤
            ∫ χ : PontryaginDual G₀, (W χ * u_fun χ) * h χ ∂(plancherelMeasure μ₀) :=
        setIntegral_le_integral hWu_h_int (.of_forall hWu_h_nonneg)
      have hint_sub_eq :
          (∫ χ in K, (max (h χ) 0 - δ₀) ∂(plancherelMeasure μ₀)) =
            (∫ χ in K, max (h χ) 0 ∂(plancherelMeasure μ₀)) -
              δ₀ * (plancherelMeasure μ₀).real K := by
        rw [integral_sub
          (ContinuousOn.integrableOn_compact hK (hh_cont.max continuous_const).continuousOn)
          (integrableOn_const (hs := hK.measure_lt_top.ne) (hC := eNorm_ne_top))]
        simp [integral_const, smul_eq_mul, mul_comm, Measure.real]
      have hδ₀_K_le : δ₀ * (plancherelMeasure μ₀).real K ≤ ε := by
        have h1 : (plancherelMeasure μ₀).real K ≤ (plancherelMeasure μ₀).real K + 1 :=
          le_add_of_nonneg_right zero_le_one
        calc δ₀ * (plancherelMeasure μ₀).real K
            ≤ δ₀ * ((plancherelMeasure μ₀).real K + 1) :=
              mul_le_mul_of_nonneg_left h1 hδ₀_pos.le
          _ = ε / 2 := by
              dsimp only [δ₀]
              field_simp [(show 0 < (plancherelMeasure μ₀).real K + 1 by positivity).ne']
          _ ≤ ε := half_le_self hε.le
      linarith
    have hK_sum_le :
        (∫ χ in K, ‖fhat χ‖ ∂(plancherelMeasure μ₀)) ≤
          (∫ χ in K, max (1 * (fhat χ).re) 0 ∂(plancherelMeasure μ₀)) +
          (∫ χ in K, max ((-1) * (fhat χ).re) 0 ∂(plancherelMeasure μ₀)) +
          (∫ χ in K, max (1 * (fhat χ).im) 0 ∂(plancherelMeasure μ₀)) +
          (∫ χ in K, max ((-1) * (fhat χ).im) 0 ∂(plancherelMeasure μ₀)) := by
      have hi1 : IntegrableOn (fun χ ↦ max (1 * (fhat χ).re) 0) K (plancherelMeasure μ₀) :=
        ContinuousOn.integrableOn_compact hK
          (((Complex.continuous_re.comp hfhat_cont).const_mul 1).max continuous_const).continuousOn
      have hi2 : IntegrableOn (fun χ ↦ max ((-1) * (fhat χ).re) 0) K (plancherelMeasure μ₀) :=
        ContinuousOn.integrableOn_compact hK
          (((Complex.continuous_re.comp hfhat_cont).const_mul (-1)).max
            continuous_const).continuousOn
      have hi3 : IntegrableOn (fun χ ↦ max (1 * (fhat χ).im) 0) K (plancherelMeasure μ₀) :=
        ContinuousOn.integrableOn_compact hK
          (((Complex.continuous_im.comp hfhat_cont).const_mul 1).max continuous_const).continuousOn
      have hi4 : IntegrableOn (fun χ ↦ max ((-1) * (fhat χ).im) 0) K (plancherelMeasure μ₀) :=
        ContinuousOn.integrableOn_compact hK
          (((Complex.continuous_im.comp hfhat_cont).const_mul (-1)).max
            continuous_const).continuousOn
      have hsum_int :
          (∫ χ in K,
            (max (1 * (fhat χ).re) 0 + max ((-1) * (fhat χ).re) 0 +
              max (1 * (fhat χ).im) 0 + max ((-1) * (fhat χ).im) 0)
            ∂(plancherelMeasure μ₀)) =
          (∫ χ in K, max (1 * (fhat χ).re) 0 ∂(plancherelMeasure μ₀)) +
            (∫ χ in K, max ((-1) * (fhat χ).re) 0 ∂(plancherelMeasure μ₀)) +
            (∫ χ in K, max (1 * (fhat χ).im) 0 ∂(plancherelMeasure μ₀)) +
            (∫ χ in K, max ((-1) * (fhat χ).im) 0 ∂(plancherelMeasure μ₀)) := by
        simpa only [Pi.add_apply] using
          (integral_add ((hi1.add hi2).add hi3) hi4).trans
            (congrArg₂ (· + ·)
              ((integral_add (hi1.add hi2) hi3).trans
                (congrArg₂ (· + ·) (integral_add hi1 hi2) rfl)) rfl)
      rw [← hsum_int]
      refine setIntegral_mono_on (ContinuousOn.integrableOn_compact hK hfhat_cont.continuousOn).norm
        (((hi1.add hi2).add hi3).add hi4) hK.isClosed.measurableSet fun χ _ ↦ ?_
      have hnorm_le := Complex.norm_le_abs_re_add_abs_im (fhat χ)
      have hre_abs : |(fhat χ).re| = max (1 * (fhat χ).re) 0 + max ((-1) * (fhat χ).re) 0 := by
        rcases le_total 0 (fhat χ).re with hpos | hneg
        · rw [abs_of_nonneg hpos, one_mul, max_eq_left hpos, max_eq_right (by linarith), add_zero]
        · rw [abs_of_nonpos hneg, one_mul, max_eq_right hneg, max_eq_left (by linarith), zero_add]
          ring
      have him_abs : |(fhat χ).im| = max (1 * (fhat χ).im) 0 + max ((-1) * (fhat χ).im) 0 := by
        rcases le_total 0 (fhat χ).im with hpos | hneg
        · rw [abs_of_nonneg hpos, one_mul, max_eq_left hpos, max_eq_right (by linarith), add_zero]
        · rw [abs_of_nonpos hneg, one_mul, max_eq_right hneg, max_eq_left (by linarith), zero_add]
          ring
      linarith
    have hb1 := hpart_bound false 1 (by norm_num)
    have hb2 := hpart_bound false (-1) (by norm_num)
    have hb3 := hpart_bound true 1 (by norm_num)
    have hb4 := hpart_bound true (-1) (by norm_num)
    simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2 hb3 hb4
    linarith
  let μP : Measure (PontryaginDual G₀) := plancherelMeasure μ₀
  have hμP_reg : μP.Regular := PontryaginDual.plancherelMeasure_regular μ₀
  let B : ℝ≥0∞ := ENNReal.ofReal (4 * C_f)
  have hK_lintegral : ∀ K : Set (PontryaginDual G₀), IsCompact K →
      ∫⁻ χ in K, ‖fhat χ‖ₑ ∂μP ≤ B := fun K hK ↦ by
    have hfin : IntegrableOn fhat K (plancherelMeasure μ₀) :=
      ContinuousOn.integrableOn_compact hK hfhat_cont.continuousOn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hfin]
    exact ENNReal.ofReal_le_ofReal (hcompact_bound K hK)
  let U : ℕ → Set (PontryaginDual G₀) := fun n ↦
    {χ | ((n + 1 : ℝ≥0)⁻¹) < ‖fhat χ‖₊}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ isOpen_lt continuous_const hfhat_cont.nnNorm
  have hU_lt_top : ∀ n : ℕ, μP (U n) < ⊤ := fun n ↦ by
    have hinner : μP (U n) = ⨆ (K ⊆ U n) (_ : IsCompact K), μP K :=
      hμP_reg.innerRegular.measure_eq_iSup (hU_open n)
    rw [hinner]
    have hsup_le :
        (⨆ (K ⊆ U n) (_ : IsCompact K), μP K) ≤
          ENNReal.ofReal ((n + 1 : ℝ) * (4 * C_f)) := by
      refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
      have hlow : ∀ χ ∈ K, ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ ‖fhat χ‖ₑ := fun χ hχK ↦ by
        have hlt : ((n + 1 : ℝ≥0)⁻¹) < ‖fhat χ‖₊ := hKU hχK
        have hltR : (n + 1 : ℝ)⁻¹ ≤ ‖fhat χ‖ := by exact_mod_cast le_of_lt hlt
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hltR
      have hmul_le : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * μP K ≤ ∫⁻ χ in K, ‖fhat χ‖ₑ ∂μP := by
        have := setLIntegral_mono' (μ := μP) hK.isClosed.measurableSet hlow
        simpa [setLIntegral_const] using this
      have hpos_inv : (0 : ℝ≥0∞) < ENNReal.ofReal ((n + 1 : ℝ)⁻¹) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hK_le : μP K ≤ B / ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_inv.ne') (Or.inl ENNReal.ofReal_lt_top.ne)]
        rw [mul_comm]
        exact hmul_le.trans (hK_lintegral K hK)
      refine hK_le.trans ?_
      dsimp only [B]
      rw [← ENNReal.ofReal_div_of_pos (by positivity), div_inv_eq_mul, mul_comm]
    exact hsup_le.trans_lt ENNReal.ofReal_lt_top
  have hex_approx : ∀ (n m : ℕ), ∃ K : Set (PontryaginDual G₀),
      IsCompact K ∧ K ⊆ U n ∧ μP (U n \ K) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro n m
    rcases eq_zero_or_pos (μP (U n)) with h0 | hpos
    · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
      simp [h0]
    · have hinner : μP (U n) = ⨆ (K ⊆ U n) (_ : IsCompact K), μP K :=
        hμP_reg.innerRegular.measure_eq_iSup (hU_open n)
      have heps_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hlt : μP (U n) - ENNReal.ofReal ((1 / 2 : ℝ) ^ m) <
          ⨆ (K ⊆ U n) (_ : IsCompact K), μP K := by
        rw [← hinner]
        exact ENNReal.sub_lt_self (hU_lt_top n).ne hpos.ne' heps_pos.ne'
      obtain ⟨K, hlt₁⟩ := lt_iSup_iff.mp hlt
      obtain ⟨hKU, hlt₂⟩ := lt_iSup_iff.mp hlt₁
      obtain ⟨hK', hK_gt⟩ := lt_iSup_iff.mp hlt₂
      refine ⟨K, hK', hKU, ?_⟩
      rw [measure_sdiff hKU hK'.isClosed.nullMeasurableSet hK'.measure_lt_top.ne]
      exact tsub_le_iff_right.mpr
        ((tsub_le_iff_right.mp (le_of_lt hK_gt)).trans (by rw [add_comm]))
  choose K_seq hK_comp hK_sub hK_diff using hex_approx
  let L : ℕ → Set (PontryaginDual G₀) := fun m ↦
    ⋃ j ∈ Finset.range (m + 1), ⋃ n ∈ Finset.range (m + 1), K_seq n j
  have hL_comp : ∀ m : ℕ, IsCompact (L m) := fun m ↦
    Finset.isCompact_biUnion _ fun j _ ↦ Finset.isCompact_biUnion _ fun n _ ↦ hK_comp n j
  have hL_mono : Monotone L := fun m₁ m₂ hm χ hχ ↦ by
    simp only [L, mem_iUnion] at hχ ⊢
    obtain ⟨j, hj, n, hn, hmem⟩ := hχ
    refine ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj)
      (Nat.add_le_add_right hm 1)), n, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn)
      (Nat.add_le_add_right hm 1)), hmem⟩
  let E : Set (PontryaginDual G₀) := ⋃ m : ℕ, L m
  have hU_diff_null : ∀ n : ℕ, μP (U n \ E) = 0 := fun n ↦ by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨m₀, hm₀⟩ :=
      exists_pow_lt_of_lt_one (NNReal.coe_pos.mpr hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let m : ℕ := max n m₀
    have hsubE : K_seq n m ⊆ E := subset_iUnion_of_subset m (by
      intro χ hχ
      simp only [L, mem_iUnion]
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
        n, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left n m₀)), hχ⟩)
    calc μP (U n \ E)
        ≤ μP (U n \ K_seq n m) := measure_mono (sdiff_subset_sdiff_right hsubE)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := hK_diff n m
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m₀) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by positivity) (by norm_num)
            (le_max_right n m₀))
      _ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hm₀)
      _ = 0 + (ε : ℝ≥0∞) := (zero_add _).symm
  have hsupp_cov : {χ : PontryaginDual G₀ | fhat χ ≠ 0} ⊆ ⋃ n : ℕ, U n := fun χ hχ ↦ by
    have hpos : 0 < ‖fhat χ‖₊ := nnNorm_pos.mpr hχ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hpos)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change ((n + 1 : ℝ≥0)⁻¹) < ‖fhat χ‖₊
    rw [← NNReal.coe_lt_coe]
    push_cast
    simpa [one_div] using hn
  have hae_E : ∀ᵐ χ ∂μP, χ ∉ E → fhat χ = 0 := by
    have hnull : μP ({χ : PontryaginDual G₀ | fhat χ ≠ 0} \ E) = 0 := by
      refine measure_mono_null (sdiff_subset_sdiff_left hsupp_cov) ?_
      rw [iUnion_sdiff]
      exact measure_iUnion_null hU_diff_null
    rw [ae_iff]
    refine measure_mono_null (fun χ hχ ↦ ?_) hnull
    push Not at hχ
    exact ⟨hχ.2, hχ.1⟩
  have htot_lt_top : ∫⁻ χ : PontryaginDual G₀, ‖fhat χ‖ₑ ∂μP < ⊤ := by
    have hE_meas : MeasurableSet E :=
      MeasurableSet.iUnion fun m ↦ (hL_comp m).isClosed.measurableSet
    have h_eq_E : (∫⁻ χ : PontryaginDual G₀, ‖fhat χ‖ₑ ∂μP) = ∫⁻ χ in E, ‖fhat χ‖ₑ ∂μP := by
      rw [← lintegral_indicator hE_meas]
      refine lintegral_congr_ae (hae_E.mono fun χ hχ ↦ ?_)
      by_cases hχE : χ ∈ E
      · rw [indicator_of_mem hχE]
      · rw [indicator_of_notMem hχE]
        dsimp only
        rw [hχ hχE, eNorm_zero]
    have h_sup_E :
        (∫⁻ χ in E, ‖fhat χ‖ₑ ∂μP) = ⨆ m : ℕ, ∫⁻ χ in L m, ‖fhat χ‖ₑ ∂μP := by
      have h_ind_eq :
          (E.indicator fun χ ↦ ‖fhat χ‖ₑ) =
            fun χ ↦ ⨆ m : ℕ, (L m).indicator (fun χ ↦ ‖fhat χ‖ₑ) χ := by
        ext χ
        by_cases hχE : χ ∈ E
        · rw [indicator_of_mem hχE]
          obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hχE
          refine le_antisymm ?_ (iSup_le fun m ↦ indicator_le_self _ _ χ)
          exact le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀])
        · rw [indicator_of_notMem hχE]
          have hnot : ∀ m : ℕ, χ ∉ L m := fun m hm ↦ hχE (mem_iUnion.mpr ⟨m, hm⟩)
          simp [indicator_of_notMem, hnot]
      rw [← lintegral_indicator hE_meas, h_ind_eq, lintegral_iSup]
      · refine iSup_congr fun m ↦ ?_
        exact lintegral_indicator (hL_comp m).isClosed.measurableSet _
      · exact fun m ↦
          (hfhat_cont.measurable.eNorm).indicator (hL_comp m).isClosed.measurableSet
      · exact fun m₁ m₂ hm χ ↦
          indicator_le_indicator_of_subset (hL_mono hm) (fun _ ↦ bot_le) χ
    rw [h_eq_E, h_sup_E]
    refine (iSup_le fun m ↦ hK_lintegral (L m) (hL_comp m)).trans_lt ENNReal.ofReal_lt_top
  rw [dualHaarMeasure_def]
  change Integrable fhat (plancherelMeasure μ₀)
  exact ⟨hfhat_cont.aestronglyMeasurable, htot_lt_top⟩

/-- **Fourier Inversion Formula (Theorem 1.3.3, `main.tex` line 280)**: for any locally compact
Hausdorff abelian group `G₀` with regular Haar measure `μ₀` and dual Haar measure
`dualHaarMeasure μ₀`, every $f \in V^1(G_0)$ satisfies
$$f(g) = \int_{\widehat{G_0}} \hat{f}(\chi)\,\chi(g)\,d\chi$$
for all $g \in G_0$. -/
theorem fourierInversion_of_mem_positiveTypeL1 (μ₀ : Measure G₀)
    [MeasurableSpace (PontryaginDual G₀)] [BorelSpace (PontryaginDual G₀)]
    [μ₀.IsHaarMeasure] [μ₀.Regular] {f : G₀ → ℂ}
    (hf : f ∈ positiveTypeL1Submodule G₀ μ₀) (g : G₀) :
    f g = ∫ χ : PontryaginDual G₀, l1FourierTransform μ₀ f χ * (χ g : ℂ)
      ∂(dualHaarMeasure μ₀) := by
  rw [dualHaarMeasure_def, ← PontryaginDual.l1InverseFourierTransform_def]
  exact PontryaginDual.eq_l1InverseFourierTransform_l1FourierTransform_of_continuous μ₀
    (continuous_of_mem_positiveTypeSubmodule hf.1) hf.2
    (dualHaarMeasure_def μ₀ ▸ integrable_l1FourierTransform_of_mem_positiveTypeL1 μ₀ hf) g

end FourierInversionV1

/-! ### Part 3: Fourier Inversion on Restricted Direct Products -/

section RestrictedDirectProductInversion

/-- **Fourier Inversion Formula on Restricted Direct Products (Theorem 1.3.3, `main.tex` lines
278–283)**: for a restricted direct product $G = \prod'_\nu G_\nu$ equipped with the restricted
Haar measure `restrictedHaarMeasure I_inf H μ`, every $f \in V^1(G)$ has integrable Fourier
transform $\hat{f} \in L^1(\widehat{G}, \widehat{dg})$ and satisfies
$$f(g) = \int_{\widehat{G}} \hat{f}(\chi)\,\chi(g)\,d\chi$$
for every $g \in G$. -/
theorem fourierInversion_restrictedDirectProduct_of_mem_positiveTypeL1
    {I : Type*} (I_inf : Finset I) {G : I → Type*}
    [∀ ν, CommGroup (G ν)] [∀ ν, TopologicalSpace (G ν)]
    [∀ ν, T2Space (G ν)]
    (H : ∀ ν, Subgroup (G ν))
    [IsTopologicalGroup (RestrictedDirectProduct I_inf G H)]
    [LocallyCompactSpace (RestrictedDirectProduct I_inf G H)]
    [MeasurableSpace (RestrictedDirectProduct I_inf G H)]
    [BorelSpace (RestrictedDirectProduct I_inf G H)]
    [MeasurableSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    [BorelSpace (PontryaginDual (RestrictedDirectProduct I_inf G H))]
    [∀ ν, MeasurableSpace (G ν)]
    (μ : ∀ ν, Measure (G ν))
    [(restrictedHaarMeasure I_inf H μ).IsHaarMeasure]
    [(restrictedHaarMeasure I_inf H μ).Regular]
    {f : RestrictedDirectProduct I_inf G H → ℂ}
    (hf : f ∈ positiveTypeL1Submodule (RestrictedDirectProduct I_inf G H)
      (restrictedHaarMeasure I_inf H μ))
    (g : RestrictedDirectProduct I_inf G H) :
    f g = ∫ χ : PontryaginDual (RestrictedDirectProduct I_inf G H),
      l1FourierTransform (restrictedHaarMeasure I_inf H μ) f χ * (χ g : ℂ)
        ∂(dualHaarMeasure (restrictedHaarMeasure I_inf H μ)) :=
  fourierInversion_of_mem_positiveTypeL1 (restrictedHaarMeasure I_inf H μ) hf g

end RestrictedDirectProductInversion

end Papers.arxiv_2307_12007
