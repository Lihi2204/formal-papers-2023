module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2308_14336.GeneralTradeoff
public import Papers.arxiv_2308_14336.SensingOptimalDist

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Achievable Communication Rate and Mutual Information Chain Rule (`arXiv:2308.14336v1`)

This module formalizes the communication-rate formulation in Section 1 (Eq. (1),
lines 55--63) and Section 2 (Eqs. (14)--(17), lines 184--229) of Yifeng Xiong, Fan Liu,
and Marco Lops, *Generalized Deterministic-Random Tradeoff in Integrated Sensing and Communications:
The Sensing-Optimal Operating Point* (`arXiv:2308.14336v1`), using the canonical Markov channel
mutual information `InformationTheory.channelMutualInfo` and conditional kernel disintegration
`condInputKernel` from `Papers.«arxiv-2308.14336».SensingOptimalDist`.

1. **Channel-State Mutual Information and Chain-Rule Decomposition** (Section 2, Eq. (14),
   lines 185--191):
   `condStateMutualInfo`, `condStateCostMutualInfo`, `condStateSliceMutualInfo`,
   the mutual information chain rule `condStateMutualInfo_eq_cost_add_lintegral_cond`, and Dirac
   and two-point cost specializations.
2. **Extended-Real Rate Functionals, Dominance, and Strict DRT Rate Loss** (Section 1, Eq. (1),
   lines 55--63; Section 2, Eqs. (15a)--(15b), lines 192--201): `ℝ≥0∞`-valued functionals
   `commRateFunctional`,
   `isacAchievableRate`, `sensingOptimalRate`, and `unconstrainedRate` parameterized by domain
   `S : Set X`, finite `.toReal` bridges for `0 < T` and finite mutual information, dominance
   $R_{\mathrm{SC}} \le R_{\mathrm{ISAC}} \le R_{\max}$, and strict rate loss
   $R_{\mathrm{SC}} < R_{\max}$.
3. **Complete `sensingOptimalRate` (`sSup`) Characterizations across Proposition 1 Regimes**
   (Section 2, Eqs. (15a)--(17), lines 202--226): Case 1 ($C \in \widetilde{\mathcal{G}}$),
   Case 2 ($C \ge \max \widetilde{\mathcal{G}}$), and Case 3 ($|\mathcal{S}[\tilde{g}, C]| = 2$,
   both without compactness on `S` and via `exists_dual_line_and_isSensingOptimalDist_of_isCompact`
   under `IsCompact S` + Slater).

## Main declarations

* `Papers.«arxiv-2308.14336».condStateMutualInfo`,
  `Papers.«arxiv-2308.14336».condStateCostMutualInfo`,
  `Papers.«arxiv-2308.14336».condStateSliceMutualInfo`,
  `Papers.«arxiv-2308.14336».condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel`
* `Papers.«arxiv-2308.14336».condStateCostMutualInfo_eq_zero_of_map_eq_dirac`,
  `Papers.«arxiv-2308.14336».channelMutualInfo_eq_cost_add_lintegral_cond`,
  `Papers.«arxiv-2308.14336».condStateMutualInfo_eq_cost_add_lintegral_cond`,
  `Papers.«arxiv-2308.14336».condStateMutualInfo_of_map_eq_dirac`,
  `Papers.«arxiv-2308.14336».condStateMutualInfo_of_map_eq_twoPoint`
* `Papers.«arxiv-2308.14336».commRateFunctional`, `Papers.«arxiv-2308.14336».isacAchievableRate`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate`, `Papers.«arxiv-2308.14336».unconstrainedRate`
* `Papers.«arxiv-2308.14336».isISACFeasible_of_isSensingOptimalDist`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_le_isacAchievableRate`,
  `Papers.«arxiv-2308.14336».isacAchievableRate_le_unconstrainedRate`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_le_unconstrainedRate`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_lt_of_exists_feasible_gt`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_toReal_lt_of_exists_feasible_gt`
* `Papers.«arxiv-2308.14336».map_eq_dirac_of_ae_mem_optSliceSet`,
  `Papers.«arxiv-2308.14336».map_eq_twoPointMixtureMeasure_of_ae_mem_pair`,
  `Papers.«arxiv-2308.14336».condInputKernel_apply_of_map_eq_dirac`,
  `Papers.«arxiv-2308.14336».condInputKernel_apply_of_map_eq_twoPoint`,
  `Papers.«arxiv-2308.14336».channelMutualInfo_comp_congr_ae`
* `Papers.«arxiv-2308.14336».sensingOptimalRate_eq_sSup_slice_of_mem_scalarizedDomain`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_eq_sSup_slice_of_contact_singleton`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_eq_sSup_slice_of_ge_max`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_eq_sSup_slice_of_isCompact_of_ge_max`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_eq_sSup_twoPoint_kernel`,
  `Papers.«arxiv-2308.14336».sensingOptimalRate_eq_sSup_twoPoint_kernel_of_isCompact`,
  `Papers.«arxiv-2308.14336».exists_strict_drt_rate_loss_witness`

## Source correspondence

* Generic ISAC tradeoff rate problem Eq. (1) (Section 1, lines 55--63):
  `commRateFunctional`, `isacAchievableRate`, `isacAchievableRate_le_unconstrainedRate`
* Chain-rule mutual information decomposition (Section 2, Eq. (14), lines 185--191):
  `condStateMutualInfo`, `condStateCostMutualInfo`, `condStateSliceMutualInfo`,
  `condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel`,
  `channelMutualInfo_eq_cost_add_lintegral_cond`,
  `condStateMutualInfo_eq_cost_add_lintegral_cond`
* Sensing-optimal communication rate $R_{\mathrm{SC}}$ and DRT rate loss
  (Eqs. (15a)--(15b), lines 192--201):
  `sensingOptimalRate`, `unconstrainedRate`, `isISACFeasible_of_isSensingOptimalDist`,
  `sensingOptimalRate_le_isacAchievableRate`, `sensingOptimalRate_le_unconstrainedRate`,
  `sensingOptimalRate_lt_of_exists_feasible_gt`,
  `sensingOptimalRate_toReal_lt_of_exists_feasible_gt`
* Case 1 and Case 2 slice characterizations (lines 202--212):
  `condStateCostMutualInfo_eq_zero_of_map_eq_dirac`, `condStateMutualInfo_of_map_eq_dirac`,
  `map_eq_dirac_of_ae_mem_optSliceSet`, `condInputKernel_apply_of_map_eq_dirac`,
  `commRateFunctional_of_map_eq_dirac`, `commRateFunctional_of_ae_mem_optSliceSet`,
  `sensingOptimalRate_eq_sSup_slice_of_mem_scalarizedDomain`,
  `sensingOptimalRate_eq_sSup_slice_of_contact_singleton`,
  `sensingOptimalRate_eq_sSup_slice_of_ge_max`,
  `sensingOptimalRate_eq_sSup_slice_of_isCompact_of_ge_max`
* Case 3 two-point tangent specialization (Eqs. (16)--(17), lines 213--226):
  `condStateMutualInfo_of_map_eq_twoPoint`, `map_eq_twoPointMixtureMeasure_of_ae_mem_pair`,
  `condInputKernel_apply_of_map_eq_twoPoint`, `channelMutualInfo_comp_congr_ae`,
  `commRateFunctional_of_map_eq_twoPoint`, `commRateFunctional_of_isSensingOptimalDist_twoPoint`,
  `sensingOptimalRate_eq_sSup_twoPoint_kernel`,
  `sensingOptimalRate_eq_sSup_twoPoint_kernel_of_isCompact`

## Formalization notes

See `Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

section MeasurabilityHelpers

private lemma measurable_channelMutualInfo_cost {H X Y : Type*} [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ]
    (μ_cost : Measure ℝ) [IsProbabilityMeasure μ_cost] (μ_cond : Kernel ℝ X)
    [IsMarkovKernel μ_cond] :
    Measurable fun h : H ↦
      channelMutualInfo μ_cost ((Kernel.sectR κ h) ∘ₖ μ_cond) := by
  set stateCond : Kernel (H × ℝ) (H × X) :=
    (Kernel.deterministic Prod.fst measurable_fst) ×ₖ (Kernel.prodMkLeft H μ_cond)
  set effKernel : Kernel (H × ℝ) Y := κ ∘ₖ stateCond
  set jointKernel : Kernel H (ℝ × Y) := (Kernel.const H μ_cost) ⊗ₖ effKernel
  set prodKernel : Kernel H (ℝ × Y) := (Kernel.const H μ_cost) ×ₖ (Kernel.snd jointKernel)
  have heff : ∀ h : H, Kernel.sectR effKernel h = (Kernel.sectR κ h) ∘ₖ μ_cond := by
    intro h
    ext ξ s hs
    rw [Kernel.sectR_apply, Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs]
    have hsc : stateCond (h, ξ) = (Measure.dirac h).prod (μ_cond ξ) := by
      rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.prodMkLeft_apply]
    have hmk : Measurable fun x : H ↦ ∫⁻ y : X, κ (x, y) s ∂μ_cond ξ :=
      (κ.measurable_coe hs).lintegral_prod_right'
    rw [hsc, lintegral_prod _ (κ.measurable_coe hs).aemeasurable, lintegral_dirac' h hmk]
    rfl
  have hmeas := Kernel.measurable_klDiv jointKernel prodKernel
  convert hmeas using 1
  ext h
  rw [channelMutualInfo_eq_klDiv_compProd_prod]
  congr 1
  · rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply, heff h]
  · rw [Kernel.prod_apply, Kernel.const_apply, Kernel.snd_apply,
      Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]
    change μ_cost.prod ((Kernel.sectR κ h ∘ₖ μ_cond) ∘ₘ μ_cost) =
      μ_cost.prod (μ_cost ⊗ₘ effKernel.sectR h).snd
    rw [Measure.snd_compProd, heff h]

private lemma measurable_channelMutualInfo_slice {H X Y : Type*} [MeasurableSpace H]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ]
    (μ_cond : Kernel ℝ X) [IsMarkovKernel μ_cond] :
    Measurable fun p : H × ℝ ↦
      channelMutualInfo (μ_cond p.2) (Kernel.sectR κ p.1) := by
  set inKernel : Kernel (H × ℝ) X := Kernel.prodMkLeft H μ_cond
  set effChan : Kernel ((H × ℝ) × X) Y := κ.comap (fun q ↦ (q.1.1, q.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  set jointKernel : Kernel (H × ℝ) (X × Y) := inKernel ⊗ₖ effChan
  set prodKernel : Kernel (H × ℝ) (X × Y) := inKernel ×ₖ (Kernel.snd jointKernel)
  have heff : ∀ p : H × ℝ, Kernel.sectR effChan p = Kernel.sectR κ p.1 := by
    intro p; ext x s hs; rfl
  have hmeas := Kernel.measurable_klDiv jointKernel prodKernel
  convert hmeas using 1
  ext p
  rw [channelMutualInfo_eq_klDiv_compProd_prod]
  congr 1
  · rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.prodMkLeft_apply, heff p]
  · rw [Kernel.prod_apply, Kernel.prodMkLeft_apply, Kernel.snd_apply,
      Kernel.compProd_apply_eq_compProd_sectR, Kernel.prodMkLeft_apply]
    change (μ_cond p.2).prod ((Kernel.sectR κ p.1) ∘ₘ μ_cond p.2) =
      (μ_cond p.2).prod (μ_cond p.2 ⊗ₘ effChan.sectR p).snd
    rw [Measure.snd_compProd, heff p]

end MeasurabilityHelpers

section MutualInfoChainRule

section CoreDefs

variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

/-- The conditional mutual information
$I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid \mathbf{H}_{\mathrm{c}}) =
\int^- h,\, I(\mu, \kappa_h)\,\mathrm{d}\nu_H(h)$ for a fading communication channel
kernel $\kappa \colon H \times X \leadsto Y$ with state law $\nu_H$ and input $\mu$. -/
noncomputable def condStateMutualInfo (νH : Measure H) (κ : Kernel (H × X) Y)
    (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ h, channelMutualInfo μ (Kernel.sectR κ h) ∂νH

theorem condStateMutualInfo_def (νH : Measure H) (κ : Kernel (H × X) Y) (μ : Measure X) :
    condStateMutualInfo νH κ μ = ∫⁻ h, channelMutualInfo μ (Kernel.sectR κ h) ∂νH := by
  rfl

/-- The cost-level conditional mutual information
$I(\mathbf{Y}_{\mathrm{c}}; c(\mathbf{X}) \mid \mathbf{H}_{\mathrm{c}}) =
\int^- h,\, I(\mu \circ c^{-1}, \kappa_h \circ_k \mu_{\mathrm{cond}})\,\mathrm{d}\nu_H(h)$. -/
noncomputable def condStateCostMutualInfo [StandardBorelSpace X] [Nonempty X]
    (νH : Measure H) (κ : Kernel (H × X) Y) (c : X → ℝ) (μ : Measure X)
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] : ℝ≥0∞ :=
  ∫⁻ h, channelMutualInfo (μ.map c) ((Kernel.sectR κ h) ∘ₖ condInputKernel c μ) ∂νH

theorem condStateCostMutualInfo_def [StandardBorelSpace X] [Nonempty X]
    (νH : Measure H) (κ : Kernel (H × X) Y) (c : X → ℝ) (μ : Measure X)
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] :
    condStateCostMutualInfo νH κ c μ =
      ∫⁻ h, channelMutualInfo (μ.map c) ((Kernel.sectR κ h) ∘ₖ condInputKernel c μ) ∂νH := by
  rfl

/-- The sliced conditional mutual information
$I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi, \mathbf{H}_{\mathrm{c}}) =
\int^- h,\, I(\mu_{\mathrm{cond}}(\xi), \kappa_h)\,\mathrm{d}\nu_H(h)$ at cost level $\xi$. -/
noncomputable def condStateSliceMutualInfo [StandardBorelSpace X] [Nonempty X]
    (νH : Measure H) (κ : Kernel (H × X) Y) (c : X → ℝ) (μ : Measure X)
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] (ξ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h, channelMutualInfo (condInputKernel c μ ξ) (Kernel.sectR κ h) ∂νH

theorem condStateSliceMutualInfo_def [StandardBorelSpace X] [Nonempty X]
    (νH : Measure H) (κ : Kernel (H × X) Y) (c : X → ℝ) (μ : Measure X)
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] (ξ : ℝ) :
    condStateSliceMutualInfo νH κ c μ ξ =
      ∫⁻ h, channelMutualInfo (condInputKernel c μ ξ) (Kernel.sectR κ h) ∂νH := by
  rfl

/-- The sliced conditional mutual information at cost level $\xi$ equals the conditional channel
mutual information evaluated at the conditional slice measure `condInputKernel c μ ξ`. -/
theorem condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel
    [StandardBorelSpace X] [Nonempty X]
    (νH : Measure H) (κ : Kernel (H × X) Y) (c : X → ℝ) (μ : Measure X)
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] (ξ : ℝ) :
    condStateSliceMutualInfo νH κ c μ ξ =
      condStateMutualInfo νH κ (condInputKernel c μ ξ) := by
  rw [condStateSliceMutualInfo_def, condStateMutualInfo_def]

/-- Whenever $\mu \circ c^{-1} = \delta_{\xi_0}$ is deterministic, the cost-level conditional
mutual information vanishes: $I(\mathbf{Y}_{\mathrm{c}}; c(\mathbf{X}) \mid \mathbf{H}_{\mathrm{c}})
= 0$. -/
theorem condStateCostMutualInfo_eq_zero_of_map_eq_dirac [StandardBorelSpace X] [Nonempty X]
    (νH : Measure H) (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {c : X → ℝ} {μ : Measure X}
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] {ξ₀ : ℝ}
    (hmap : μ.map c = Measure.dirac ξ₀) :
    condStateCostMutualInfo νH κ c μ = 0 := by
  simp [condStateCostMutualInfo_def, hmap, channelMutualInfo_dirac]

end CoreDefs

variable {H X Y : Type*} [MeasurableSpace H]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Single-state mutual information chain rule: for any input probability measure $\mu$ on $X$,
measurable resource cost $c \colon X \to \mathbb{R}$, and Markov channel $\kappa \colon X \leadsto
Y$,
$I(\mu, \kappa) = I(\mu \circ c^{-1}, \kappa \circ_k \mu_{\mathrm{cond}}) +
\int^- \xi,\, I(\mu_{\mathrm{cond}}(\xi), \kappa)\,\mathrm{d}(\mu \circ c^{-1})(\xi)$. -/
theorem channelMutualInfo_eq_cost_add_lintegral_cond (μ : Measure X) [IsProbabilityMeasure μ]
    (c : X → ℝ) (hc : Measurable c) (κ : Kernel X Y) [IsMarkovKernel κ] :
    channelMutualInfo μ κ =
      channelMutualInfo (μ.map c) (κ ∘ₖ condInputKernel c μ) +
        ∫⁻ ξ, channelMutualInfo (condInputKernel c μ ξ) κ ∂(μ.map c) := by
  let μ_cost : Measure ℝ := μ.map c
  let μ_cond : Kernel ℝ X := condInputKernel c μ
  have hcomp_cond : μ_cond ∘ₘ μ_cost = μ := condInputKernel_comp_map hc μ
  have h_out : (κ ∘ₖ μ_cond) ∘ₘ μ_cost = κ ∘ₘ μ := by
    rw [← Measure.comp_assoc, hcomp_cond]
  have hmeas_kl : Measurable fun x ↦ klDiv (κ x) (κ ∘ₘ μ) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ (Kernel.const X (κ ∘ₘ μ))
  have hpoint : ∀ ξ : ℝ,
      (∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ_cond ξ) =
        klDiv ((κ ∘ₖ μ_cond) ξ) ((κ ∘ₖ μ_cond) ∘ₘ μ_cost) +
          channelMutualInfo (μ_cond ξ) κ := by
    intro ξ
    rw [← channelMutualInfo_add_klDiv_comp (μ_cond ξ) κ (κ ∘ₘ μ), add_comm,
      Kernel.comp_apply, h_out]
  have hmeas₁ : Measurable fun ξ ↦ klDiv ((κ ∘ₖ μ_cond) ξ) ((κ ∘ₖ μ_cond) ∘ₘ μ_cost) := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv (κ ∘ₖ μ_cond) (Kernel.const ℝ ((κ ∘ₖ μ_cond) ∘ₘ μ_cost))
  calc
    channelMutualInfo μ κ
      = ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ := channelMutualInfo_eq_lintegral_klDiv μ κ
    _ = ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂(μ_cost.bind μ_cond) := by rw [hcomp_cond]
    _ = ∫⁻ ξ, ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ_cond ξ ∂μ_cost :=
        Measure.lintegral_bind μ_cond.aemeasurable hmeas_kl.aemeasurable
    _ = ∫⁻ ξ, (klDiv ((κ ∘ₖ μ_cond) ξ) ((κ ∘ₖ μ_cond) ∘ₘ μ_cost) +
          channelMutualInfo (μ_cond ξ) κ) ∂μ_cost := by simp_rw [hpoint]
    _ = (∫⁻ ξ, klDiv ((κ ∘ₖ μ_cond) ξ) ((κ ∘ₖ μ_cond) ∘ₘ μ_cost) ∂μ_cost) +
          ∫⁻ ξ, channelMutualInfo (μ_cond ξ) κ ∂μ_cost := lintegral_add_left hmeas₁ _
    _ = channelMutualInfo μ_cost (κ ∘ₖ μ_cond) +
          ∫⁻ ξ, channelMutualInfo (μ_cond ξ) κ ∂μ_cost := by
        rw [channelMutualInfo_eq_lintegral_klDiv]

/-- Measurability of the sliced conditional mutual information
$\xi \mapsto I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi,
\mathbf{H}_{\mathrm{c}})$. -/
theorem measurable_condStateSliceMutualInfo (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] (c : X → ℝ) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    Measurable (condStateSliceMutualInfo νH κ c μ) :=
  (measurable_channelMutualInfo_slice κ (condInputKernel c μ)).lintegral_prod_left'

/-- Mutual information chain-rule decomposition:
$I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid \mathbf{H}_{\mathrm{c}}) =
I(\mathbf{Y}_{\mathrm{c}}; c(\mathbf{X}) \mid \mathbf{H}_{\mathrm{c}}) +
\int^- \xi,\, I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi,
\mathbf{H}_{\mathrm{c}})\,\mathrm{d}(\mu \circ c^{-1})(\xi)$. -/
theorem condStateMutualInfo_eq_cost_add_lintegral_cond (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : X → ℝ) (hc : Measurable c) :
    condStateMutualInfo νH κ μ =
      condStateCostMutualInfo νH κ c μ +
        ∫⁻ ξ, condStateSliceMutualInfo νH κ c μ ξ ∂(μ.map c) := by
  have : IsProbabilityMeasure (μ.map c) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hpoint : ∀ h : H,
      channelMutualInfo μ (Kernel.sectR κ h) =
        channelMutualInfo (μ.map c) ((Kernel.sectR κ h) ∘ₖ condInputKernel c μ) +
          ∫⁻ ξ, channelMutualInfo (condInputKernel c μ ξ) (Kernel.sectR κ h) ∂(μ.map c) :=
    fun h ↦ channelMutualInfo_eq_cost_add_lintegral_cond μ c hc (Kernel.sectR κ h)
  rw [condStateMutualInfo_def, condStateCostMutualInfo_def]
  simp_rw [hpoint, condStateSliceMutualInfo_def]
  have hmeas_cost := measurable_channelMutualInfo_cost κ (μ.map c) (condInputKernel c μ)
  have hmeas_slice := measurable_channelMutualInfo_slice κ (condInputKernel c μ)
  rw [lintegral_add_left hmeas_cost]
  congr 1
  exact lintegral_lintegral_swap hmeas_slice.aemeasurable

/-- Single-point cost mutual information specialization: when $\mu \circ c^{-1} = \delta_{\xi_0}$,
$I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid \mathbf{H}_{\mathrm{c}}) =
I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_0, \mathbf{H}_{\mathrm{c}})$. -/
theorem condStateMutualInfo_of_map_eq_dirac (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₀ : ℝ}
    (hmap : μ.map c = Measure.dirac ξ₀) :
    condStateMutualInfo νH κ μ = condStateSliceMutualInfo νH κ c μ ξ₀ := by
  rw [condStateMutualInfo_eq_cost_add_lintegral_cond νH κ μ c hc,
    condStateCostMutualInfo_eq_zero_of_map_eq_dirac νH κ hmap, zero_add, hmap,
    lintegral_dirac' ξ₀ (measurable_condStateSliceMutualInfo νH κ c μ)]

/-- Two-point cost mutual information specialization: when $\mu \circ c^{-1} =
p_1 \delta_{\xi_1} + p_2 \delta_{\xi_2}$,
$I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid \mathbf{H}_{\mathrm{c}}) =
I(\mathbf{Y}_{\mathrm{c}}; c(\mathbf{X}) \mid \mathbf{H}_{\mathrm{c}}) +
p_1 I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_1, \mathbf{H}_{\mathrm{c}}) +
p_2 I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_2, \mathbf{H}_{\mathrm{c}})$. -/
theorem condStateMutualInfo_of_map_eq_twoPoint (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₁ ξ₂ C : ℝ}
    (hmap : μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂) :
    condStateMutualInfo νH κ μ =
      condStateCostMutualInfo νH κ c μ +
        ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₁ +
        ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₂ := by
  have hmeas := measurable_condStateSliceMutualInfo νH κ c μ
  rw [condStateMutualInfo_eq_cost_add_lintegral_cond νH κ μ c hc, hmap,
    twoPointMixtureMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' ξ₁ hmeas, lintegral_dirac' ξ₂ hmeas,
    smul_eq_mul, smul_eq_mul, add_assoc]

end MutualInfoChainRule

section CommunicationRateOptimization

section RateDefs

variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

/-- The extended-real per-channel-use communication rate functional
$R(\mu) = T^{-1} I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid \mathbf{H}_{\mathrm{c}})
\in [0, \infty]$. -/
noncomputable def commRateFunctional (T : ℕ) (νH : Measure H) (κ : Kernel (H × X) Y)
    (μ : Measure X) : ℝ≥0∞ :=
  (T : ℝ≥0∞)⁻¹ * condStateMutualInfo νH κ μ

theorem commRateFunctional_def (T : ℕ) (νH : Measure H) (κ : Kernel (H × X) Y)
    (μ : Measure X) :
    commRateFunctional T νH κ μ = (T : ℝ≥0∞)⁻¹ * condStateMutualInfo νH κ μ := by
  rfl

/-- For positive blocklength $0 < T$ and finite conditional mutual information, the communication
rate functional `commRateFunctional T νH κ μ` is finite. -/
theorem commRateFunctional_ne_top {T : ℕ} (hT : 0 < T) (νH : Measure H)
    (κ : Kernel (H × X) Y) (μ : Measure X) (hfin : condStateMutualInfo νH κ μ ≠ ∞) :
    commRateFunctional T νH κ μ ≠ ∞ := by
  rw [commRateFunctional_def]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hT.ne')) hfin

/-- For positive blocklength $0 < T$, `commRateFunctional T νH κ μ` is finite if and only if
`condStateMutualInfo νH κ μ` is finite. -/
theorem commRateFunctional_ne_top_iff {T : ℕ} (hT : 0 < T) (νH : Measure H)
    (κ : Kernel (H × X) Y) (μ : Measure X) :
    commRateFunctional T νH κ μ ≠ ∞ ↔ condStateMutualInfo νH κ μ ≠ ∞ := by
  refine ⟨fun h htop ↦ h ?_, commRateFunctional_ne_top hT νH κ μ⟩
  rw [commRateFunctional_def, htop,
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top T))]

/-- Exact `ENNReal.ofReal` representation of `commRateFunctional T νH κ μ` for $0 < T$ and finite
conditional mutual information. -/
theorem commRateFunctional_eq_ofReal {T : ℕ} (hT : 0 < T) (νH : Measure H)
    (κ : Kernel (H × X) Y) (μ : Measure X) (hfin : condStateMutualInfo νH κ μ ≠ ∞) :
    commRateFunctional T νH κ μ =
      ENNReal.ofReal ((T : ℝ)⁻¹ * (condStateMutualInfo νH κ μ).toReal) := by
  have hrate_ne := commRateFunctional_ne_top hT νH κ μ hfin
  have hreal : (commRateFunctional T νH κ μ).toReal =
      (T : ℝ)⁻¹ * (condStateMutualInfo νH κ μ).toReal := by
    rw [commRateFunctional_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← hreal, ENNReal.ofReal_toReal hrate_ne]

/-- Finite real-valued bridge for `commRateFunctional T νH κ μ` when $0 < T$ and conditional
mutual information is finite. -/
theorem commRateFunctional_toReal {T : ℕ} (hT : 0 < T) (νH : Measure H)
    (κ : Kernel (H × X) Y) (μ : Measure X) (hfin : condStateMutualInfo νH κ μ ≠ ∞) :
    (commRateFunctional T νH κ μ).toReal =
      (T : ℝ)⁻¹ * (condStateMutualInfo νH κ μ).toReal := by
  rw [commRateFunctional_eq_ofReal hT νH κ μ hfin,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) ENNReal.toReal_nonneg)]

/-- The achievable communication rate on the ISAC Pareto front over waveform distributions
supported $\mu$-a.e. on $S \subseteq X$ satisfying $\mathbb{E}\{e(\mathbf{X})\} \le E$ and
$\mathbb{E}\{c(\mathbf{X})\} \le C$. -/
noncomputable def isacAchievableRate (T : ℕ) (S : Set X) (e c : X → ℝ) (E C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) : ℝ≥0∞ :=
  sSup (commRateFunctional T νH κ '' {μ : Measure X | IsISACFeasible S e c E C μ})

theorem isacAchievableRate_def (T : ℕ) (S : Set X) (e c : X → ℝ) (E C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) :
    isacAchievableRate T S e c E C νH κ =
      sSup (commRateFunctional T νH κ '' {μ : Measure X | IsISACFeasible S e c E C μ}) := by
  rfl

/-- The maximum achievable communication rate $R_{\mathrm{SC}}$ at the sensing-optimal operating
point on $S \subseteq X$ under budget $C$. -/
noncomputable def sensingOptimalRate (T : ℕ) (S : Set X) (e c : X → ℝ) (C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) : ℝ≥0∞ :=
  sSup (commRateFunctional T νH κ '' {μ : Measure X | IsSensingOptimalDist S e c C μ})

theorem sensingOptimalRate_def (T : ℕ) (S : Set X) (e c : X → ℝ) (C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) :
    sensingOptimalRate T S e c C νH κ =
      sSup (commRateFunctional T νH κ '' {μ : Measure X | IsSensingOptimalDist S e c C μ}) := by
  rfl

/-- The unconstrained communication capacity $R_{\max}$ on $S \subseteq X$ under the resource
budget constraint $\mathbb{E}\{c(\mathbf{X})\} \le C$ without sensing constraints. -/
noncomputable def unconstrainedRate (T : ℕ) (S : Set X) (e c : X → ℝ) (C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) : ℝ≥0∞ :=
  sSup (commRateFunctional T νH κ '' {μ : Measure X | IsSensingCostFeasible S e c C μ})

theorem unconstrainedRate_def (T : ℕ) (S : Set X) (e c : X → ℝ) (C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) :
    unconstrainedRate T S e c C νH κ =
      sSup (commRateFunctional T νH κ '' {μ : Measure X | IsSensingCostFeasible S e c C μ}) := by
  rfl

/-- Any sensing-optimal distribution on $S$ achieving $\mathbb{E}\{e(\mathbf{X})\} \le E$ is
ISAC-feasible at $(E, C)$. -/
theorem isISACFeasible_of_isSensingOptimalDist {S : Set X} {e c : X → ℝ} {E C : ℝ}
    {μ : Measure X} (hopt : IsSensingOptimalDist S e c C μ)
    (hE : expectedSensingMetric e μ ≤ E) :
    IsISACFeasible S e c E C μ := by
  obtain ⟨hfeas, _⟩ := (isSensingOptimalDist_iff S e c C μ).mp hopt
  obtain ⟨hprob, hS, he, hc, hC⟩ := (isSensingCostFeasible_iff S e c C μ).mp hfeas
  exact (isISACFeasible_iff S e c E C μ).mpr ⟨hprob, hS, he, hc, hE, hC⟩

/-- When the sensing threshold $E$ accommodates all sensing-optimal distributions on $S$,
$R_{\mathrm{SC}} \le R_{\mathrm{ISAC}}(E, C)$. -/
theorem sensingOptimalRate_le_isacAchievableRate {T : ℕ} {S : Set X} {e c : X → ℝ} {E C : ℝ}
    {νH : Measure H} {κ : Kernel (H × X) Y}
    (hE : ∀ μ : Measure X, IsSensingOptimalDist S e c C μ → expectedSensingMetric e μ ≤ E) :
    sensingOptimalRate T S e c C νH κ ≤ isacAchievableRate T S e c E C νH κ :=
  sSup_le_sSup (Set.image_mono fun _ h ↦ isISACFeasible_of_isSensingOptimalDist h (hE _ h))

/-- Every ISAC-feasible rate cannot exceed the unconstrained capacity on $S$:
$R_{\mathrm{ISAC}}(E, C) \le R_{\max}$. -/
theorem isacAchievableRate_le_unconstrainedRate (T : ℕ) (S : Set X) (e c : X → ℝ) (E C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) :
    isacAchievableRate T S e c E C νH κ ≤ unconstrainedRate T S e c C νH κ := by
  refine sSup_le_sSup (Set.image_mono fun μ h ↦ ?_)
  obtain ⟨hprob, hS, he, hc, _, hC⟩ := (isISACFeasible_iff S e c E C μ).mp h
  exact (isSensingCostFeasible_iff S e c C μ).mpr ⟨hprob, hS, he, hc, hC⟩

/-- DRT rate dominance on $S$: sensing-optimal distributions are cost-feasible, so
$R_{\mathrm{SC}} \le R_{\max}$. -/
theorem sensingOptimalRate_le_unconstrainedRate (T : ℕ) (S : Set X) (e c : X → ℝ) (C : ℝ)
    (νH : Measure H) (κ : Kernel (H × X) Y) :
    sensingOptimalRate T S e c C νH κ ≤ unconstrainedRate T S e c C νH κ :=
  sSup_le_sSup (Set.image_mono fun μ h ↦ ((isSensingOptimalDist_iff S e c C μ).mp h).1)

/-- Strict DRT rate loss in `ℝ≥0∞`: whenever a budget-feasible distribution $\mu_{\mathrm{comm}}$
has rate strictly exceeding a uniform upper bound $r$ on all sensing-optimal distributions,
$R_{\mathrm{SC}} < R_{\max}$. -/
theorem sensingOptimalRate_lt_of_exists_feasible_gt {T : ℕ} {S : Set X} {e c : X → ℝ} {C : ℝ}
    {νH : Measure H} {κ : Kernel (H × X) Y} {μ_comm : Measure X}
    (hfeas_comm : IsSensingCostFeasible S e c C μ_comm) {r : ℝ≥0∞}
    (hr : r < commRateFunctional T νH κ μ_comm)
    (hle : ∀ μ : Measure X, IsSensingOptimalDist S e c C μ → commRateFunctional T νH κ μ ≤ r) :
    sensingOptimalRate T S e c C νH κ < unconstrainedRate T S e c C νH κ := by
  have hsup_le : sensingOptimalRate T S e c C νH κ ≤ r :=
    sSup_le (by rintro _ ⟨μ, hμ, rfl⟩; exact hle μ hμ)
  have hcomm_le : commRateFunctional T νH κ μ_comm ≤ unconstrainedRate T S e c C νH κ :=
    le_sSup ⟨μ_comm, hfeas_comm, rfl⟩
  exact hsup_le.trans_lt (hr.trans_le hcomm_le)

/-- Strict DRT rate loss for $0 < T$ from a uniform mutual-information gap: if every
sensing-optimal distribution has conditional mutual information at most $r$ while some
budget-feasible $\mu_{\mathrm{comm}}$ exceeds $r$, then $R_{\mathrm{SC}} < R_{\max}$. -/
theorem sensingOptimalRate_lt_of_exists_mutualInfo_gt {T : ℕ} (hT : 0 < T) {S : Set X}
    {e c : X → ℝ} {C : ℝ} {νH : Measure H} {κ : Kernel (H × X) Y} {μ_comm : Measure X}
    (hfeas_comm : IsSensingCostFeasible S e c C μ_comm) {r : ℝ≥0∞}
    (hr : r < condStateMutualInfo νH κ μ_comm)
    (hle : ∀ μ : Measure X, IsSensingOptimalDist S e c C μ → condStateMutualInfo νH κ μ ≤ r) :
    sensingOptimalRate T S e c C νH κ < unconstrainedRate T S e c C νH κ := by
  have hinv0 : (T : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top T)
  have hinv_top : (T : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hT.ne')
  refine sensingOptimalRate_lt_of_exists_feasible_gt hfeas_comm (r := (T : ℝ≥0∞)⁻¹ * r) ?_ ?_
  · rw [commRateFunctional_def, mul_comm _ r, mul_comm _ (condStateMutualInfo νH κ μ_comm)]
    exact ENNReal.mul_lt_mul_left hinv0 hinv_top hr
  · intro μ hμ
    rw [commRateFunctional_def]
    gcongr
    exact hle μ hμ

/-- Finite real-valued strict DRT rate loss corollary for $0 < T$ when both the witness mutual
information and the unconstrained capacity are finite. -/
theorem sensingOptimalRate_toReal_lt_of_exists_feasible_gt {T : ℕ} (hT : 0 < T) {S : Set X}
    {e c : X → ℝ} {C : ℝ} {νH : Measure H} {κ : Kernel (H × X) Y} {μ_comm : Measure X}
    (hfeas_comm : IsSensingCostFeasible S e c C μ_comm)
    (hfin_comm : condStateMutualInfo νH κ μ_comm ≠ ∞)
    (hfin_unc : unconstrainedRate T S e c C νH κ ≠ ∞) {r : ℝ≥0}
    (hr : (r : ℝ) < (T : ℝ)⁻¹ * (condStateMutualInfo νH κ μ_comm).toReal)
    (hle : ∀ μ : Measure X, IsSensingOptimalDist S e c C μ →
      commRateFunctional T νH κ μ ≤ (r : ℝ≥0∞)) :
    (sensingOptimalRate T S e c C νH κ).toReal < (unconstrainedRate T S e c C νH κ).toReal := by
  have hr_enn : (r : ℝ≥0∞) < commRateFunctional T νH κ μ_comm := by
    rw [commRateFunctional_eq_ofReal hT νH κ μ_comm hfin_comm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt r.coe_nonneg hr)).mpr hr
  exact ENNReal.toReal_strict_mono hfin_unc
    (sensingOptimalRate_lt_of_exists_feasible_gt hfeas_comm hr_enn hle)

end RateDefs

section PushforwardLaws

variable {X : Type*} [MeasurableSpace X]

private lemma map_eq_dirac_of_ae_eq {c : X → ℝ} (hc : Measurable c)
    {ρ : Measure X} [IsProbabilityMeasure ρ] {ξ : ℝ} (hρ : ∀ᵐ x ∂ρ, c x = ξ) :
    ρ.map c = Measure.dirac ξ := by
  ext s hs
  rw [Measure.map_apply hc hs, Measure.dirac_apply' _ hs]
  by_cases hξ : ξ ∈ s
  · rw [Set.indicator_of_mem hξ, Pi.one_apply]
    have hcompl : ρ (c ⁻¹' s)ᶜ = 0 := ae_iff.mp (hρ.mono fun x hx ↦ show c x ∈ s from hx ▸ hξ)
    have huniv := measure_add_measure_compl (μ := ρ) (hs.preimage hc)
    rwa [hcompl, add_zero, measure_univ] at huniv
  · rw [Set.indicator_of_notMem hξ]
    have hae : ∀ᵐ x ∂ρ, x ∉ c ⁻¹' s := hρ.mono fun x hx ↦ show c x ∉ s from hx ▸ hξ
    rw [ae_iff] at hae
    convert hae using 2
    ext x
    simp

/-- Whenever a probability measure $\mu$ is supported $\mu$-almost everywhere on an optimal slice
set $\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi_0)$, its cost pushforward is the Dirac measure
$\delta_{\xi_0}$. -/
theorem map_eq_dirac_of_ae_mem_optSliceSet {S : Set X} {e c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₀ : ℝ}
    (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c ξ₀) :
    μ.map c = Measure.dirac ξ₀ :=
  map_eq_dirac_of_ae_eq hc (hsupp.mono fun x hx ↦ ((mem_optSliceSet_iff S e c ξ₀ x).mp hx).2.1)

/-- Whenever a probability measure $\mu$ has measurable cost $c$ with mean
$\mathbb{E}[c(\mathbf{X})] = C$ and $c(x) \in \{\xi_1, \xi_2\}$ ($\xi_1 < \xi_2$) $\mu$-almost
everywhere, the cost pushforward law $\mu \circ c^{-1}$ is uniquely the two-point mixture
$p_1 \delta_{\xi_1} + p_2 \delta_{\xi_2}$. -/
theorem map_eq_twoPointMixtureMeasure_of_ae_mem_pair {c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₁ ξ₂ C : ℝ} (h₁₂ : ξ₁ < ξ₂)
    (hmean : expectedResourceCost c μ = C)
    (hsupp : ∀ᵐ x ∂μ, c x = ξ₁ ∨ c x = ξ₂) :
    μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂ ∧ ξ₁ ≤ C ∧ C ≤ ξ₂ := by
  let ν : Measure ℝ := μ.map c
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hs2 : MeasurableSet ({ξ₂} : Set ℝ) := measurableSet_singleton ξ₂
  have hs12 : MeasurableSet ({ξ₁, ξ₂} : Set ℝ) := hs2.insert ξ₁
  have hnull_compl : ν ({ξ₁, ξ₂} : Set ℝ)ᶜ = 0 := by
    have hnull : μ {x : X | ¬(c x = ξ₁ ∨ c x = ξ₂)} = 0 := ae_iff.mp hsupp
    rw [Measure.map_apply hc hs12.compl]
    convert hnull using 2; ext x; simp
  have hdecomp : ν = ν {ξ₁} • Measure.dirac ξ₁ + ν {ξ₂} • Measure.dirac ξ₂ := by
    ext s hs
    have hsplit : ν s = ν (s ∩ {ξ₁, ξ₂}) + ν (s \ {ξ₁, ξ₂}) :=
      (measure_inter_add_sdiff s hs12).symm
    have hs_diff : ν (s \ {ξ₁, ξ₂}) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl s _)).trans_eq hnull_compl)
    have hinter_eq : s ∩ {ξ₁, ξ₂} = (s ∩ {ξ₁}) ∪ (s ∩ {ξ₂}) := by ext y; simp [and_or_left]
    have hinter_disj : Disjoint (s ∩ {ξ₁}) (s ∩ {ξ₂}) :=
      Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ h₁₂.ne (hy₁.2.symm.trans hy₂.2)
    rw [hsplit, hs_diff, add_zero, hinter_eq, measure_union hinter_disj (hs.inter hs2),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    by_cases h1 : ξ₁ ∈ s <;> by_cases h2 : ξ₂ ∈ s <;>
      simp [h1, h2, Set.inter_singleton_eq_empty.mpr]
  let p₁ : ℝ := (ν {ξ₁}).toReal
  let p₂ : ℝ := (ν {ξ₂}).toReal
  have hν_fin₁ : ν {ξ₁} ≠ ∞ := measure_ne_top ν {ξ₁}
  have hν_fin₂ : ν {ξ₂} ≠ ∞ := measure_ne_top ν {ξ₂}
  have hsum_enn : ν {ξ₁} + ν {ξ₂} = 1 := by
    have hu := congrArg (fun m : Measure ℝ ↦ m Set.univ) hdecomp
    simpa only [measure_univ, add_apply, smul_apply, smul_eq_mul, mul_one] using hu.symm
  have hsum_real : p₁ + p₂ = 1 := by
    have := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_add hν_fin₁ hν_fin₂, ENNReal.toReal_one] at this
  have hmean_ν : (∫ ξ, ξ ∂ν) = C := by
    change (∫ ξ, id ξ ∂(μ.map c)) = C
    rw [integral_map hc.aemeasurable measurable_id.aestronglyMeasurable, ← expectedResourceCost_def]
    exact hmean
  have hmean_p : p₁ * ξ₁ + p₂ * ξ₂ = C := by
    rw [← hmean_ν]
    conv_rhs => rw [hdecomp]
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hν_fin₁)
        ((integrable_dirac eNorm_lt_top).smul_measure hν_fin₂),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
  obtain ⟨hp₁_eq, hp₂_eq⟩ := unique_two_point_prob_weights h₁₂.ne hsum_real hmean_p
  have h₁C : ξ₁ ≤ C := by
    have hdiff : C - ξ₁ = p₂ * (ξ₂ - ξ₁) := by
      calc C - ξ₁ = (p₁ * ξ₁ + p₂ * ξ₂) - (p₁ + p₂) * ξ₁ := by rw [hmean_p, hsum_real, one_mul]
        _ = p₂ * (ξ₂ - ξ₁) := by ring
    linarith [mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ p₂) (sub_pos.mpr h₁₂).le]
  have hC₂ : C ≤ ξ₂ := by
    have hdiff : ξ₂ - C = p₁ * (ξ₂ - ξ₁) := by
      calc ξ₂ - C = (p₁ + p₂) * ξ₂ - (p₁ * ξ₁ + p₂ * ξ₂) := by rw [hsum_real, one_mul, hmean_p]
        _ = p₁ * (ξ₂ - ξ₁) := by ring
    linarith [mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ p₁) (sub_pos.mpr h₁₂).le]
  have hν_map : ν = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂ := by
    rw [hdecomp, twoPointMixtureMeasure_def, ← hp₁_eq, ← hp₂_eq,
      ENNReal.ofReal_toReal hν_fin₁, ENNReal.ofReal_toReal hν_fin₂]
  exact ⟨hν_map, h₁C, hC₂⟩

/-- If a probability measure $\mu$ on a standard Borel space has Dirac cost pushforward
$\mu \circ c^{-1} = \delta_{\xi_0}$, then the conditional input kernel fiber at $\xi_0$ equals
$\mu$ itself. -/
theorem condInputKernel_apply_of_map_eq_dirac [StandardBorelSpace X] [Nonempty X]
    {c : X → ℝ} (hc : Measurable c) {μ : Measure X} [IsProbabilityMeasure μ] {ξ₀ : ℝ}
    (hmap : μ.map c = Measure.dirac ξ₀) :
    condInputKernel c μ ξ₀ = μ := by
  have hdir : condInputKernel c μ ∘ₘ Measure.dirac ξ₀ = condInputKernel c μ ξ₀ := by
    ext s hs
    rw [Measure.bind_apply hs (condInputKernel c μ).aemeasurable,
      lintegral_dirac' ξ₀ (Kernel.measurable_coe (condInputKernel c μ) hs)]
  rw [← hdir, ← hmap, condInputKernel_comp_map hc μ]

private lemma measure_inter_eq_of_ae_eq {c : X → ℝ} (hc : Measurable c)
    {ρ : Measure X} {ξ : ℝ} (hρ : ∀ᵐ x ∂ρ, c x = ξ) {s : Set X} :
    ρ {x : X | c x = ξ ∧ x ∈ s} = ρ s := by
  let A : Set X := {x : X | c x = ξ}
  have hs_diff : ρ (s \ A) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl s A)).trans_eq (ae_iff.mp hρ))
  have hsplit : ρ (s ∩ A) + ρ (s \ A) = ρ s :=
    measure_inter_add_sdiff s (hc (measurableSet_singleton ξ))
  rw [hs_diff, add_zero] at hsplit
  rw [← hsplit]
  congr 1; ext x; simp [A, and_comm]

private lemma measure_inter_eq_zero_of_ae_eq_ne {ρ : Measure X} {c : X → ℝ}
    {ξ ξ' : ℝ} (hne : ξ ≠ ξ') (hρ : ∀ᵐ x ∂ρ, c x = ξ') (s : Set X) :
    ρ {x : X | c x = ξ ∧ x ∈ s} = 0 := by
  have hsub : {x : X | c x = ξ ∧ x ∈ s} ⊆ {x : X | c x = ξ'}ᶜ :=
    fun _ hx hcx ↦ hne (hx.1.symm.trans hcx)
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (ae_iff.mp hρ))

private lemma condInputKernel_twoPoint_atom [StandardBorelSpace X] [Nonempty X]
    {c : X → ℝ} (hc : Measurable c) {μ ρ_a ρ_b : Measure X}
    [IsProbabilityMeasure μ]
    {ξ_a ξ_b : ℝ} (hne : ξ_a ≠ ξ_b) {p_a p_b : ℝ} (hpa : 0 < p_a)
    (hμ : μ = ENNReal.ofReal p_a • ρ_a + ENNReal.ofReal p_b • ρ_b)
    (hmap : μ.map c = ENNReal.ofReal p_a • Measure.dirac ξ_a +
      ENNReal.ofReal p_b • Measure.dirac ξ_b)
    (hρ_a : ∀ᵐ x ∂ρ_a, c x = ξ_a) (hρ_b : ∀ᵐ x ∂ρ_b, c x = ξ_b) :
    condInputKernel c μ ξ_a = ρ_a := by
  let ρ : Measure (ℝ × X) := μ.map fun x ↦ (c x, x)
  have hρ_meas : Measurable fun x : X ↦ (c x, x) := hc.prodMk measurable_id
  have hfst : ρ.fst = μ.map c := by
    change (μ.map fun x ↦ (c x, x)).map Prod.fst = μ.map c
    rw [Measure.map_map measurable_fst hρ_meas]; rfl
  have hfst_a : ρ.fst {ξ_a} = ENNReal.ofReal p_a := by
    rw [hfst, hmap, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hne]
  have hfst_ne : ρ.fst {ξ_a} ≠ 0 := by rw [hfst_a]; exact (ENNReal.ofReal_pos.mpr hpa).ne'
  ext s hs
  rw [condInputKernel_def]
  change ρ.condKernel ξ_a s = ρ_a s
  have hprod : ρ ({ξ_a} ×ˢ s) = ENNReal.ofReal p_a * ρ_a s := by
    rw [Measure.map_apply hρ_meas ((measurableSet_singleton ξ_a).prod hs), hμ, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hpre : (fun x ↦ (c x, x)) ⁻¹' ({ξ_a} ×ˢ s) = {x : X | c x = ξ_a ∧ x ∈ s} := by
      ext x; simp
    rw [hpre, measure_inter_eq_of_ae_eq hc hρ_a,
      measure_inter_eq_zero_of_ae_eq_ne hne hρ_b s, mul_zero, add_zero]
  rw [Measure.condKernel_apply_of_ne_zero hfst_ne s, hfst_a, hprod, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpa).ne' ENNReal.ofReal_ne_top, one_mul]

/-- If $\mu = p_1 \rho_1 + p_2 \rho_2$ is a strict two-point mixture ($\xi_1 < C < \xi_2$) of
probability measures $\rho_1, \rho_2$ concentrated on $c(x) = \xi_1$ and $c(x) = \xi_2$
respectively, then $\mu \circ c^{-1} = p_1 \delta_{\xi_1} + p_2 \delta_{\xi_2}$ and the
conditional input kernel recovers `condInputKernel c μ ξ₁ = ρ₁` and
`condInputKernel c μ ξ₂ = ρ₂`. -/
theorem condInputKernel_apply_of_map_eq_twoPoint [StandardBorelSpace X] [Nonempty X]
    {c : X → ℝ} (hc : Measurable c) {ρ₁ ρ₂ : Measure X}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {ξ₁ ξ₂ C : ℝ} (h₁C : ξ₁ < C) (hC₂ : C < ξ₂)
    (hρ₁ : ∀ᵐ x ∂ρ₁, c x = ξ₁) (hρ₂ : ∀ᵐ x ∂ρ₂, c x = ξ₂)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) • ρ₁ +
      ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) • ρ₂) :
    μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂ ∧
      condInputKernel c μ ξ₁ = ρ₁ ∧ condInputKernel c μ ξ₂ = ρ₂ := by
  have h₁₂ : ξ₁ < ξ₂ := h₁C.trans hC₂
  have hp₁_pos : 0 < twoPointWeight₁ ξ₁ ξ₂ C := by
    rw [twoPointWeight₁_def]; exact div_pos (sub_pos.mpr hC₂) (sub_pos.mpr h₁₂)
  have hp₂_pos : 0 < twoPointWeight₂ ξ₁ ξ₂ C := by
    rw [twoPointWeight₂_def]; exact div_pos (sub_pos.mpr h₁C) (sub_pos.mpr h₁₂)
  have hmap_sum : μ.map c =
      ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) • Measure.dirac ξ₁ +
        ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) • Measure.dirac ξ₂ := by
    rw [hμ, Measure.map_add _ _ hc, Measure.map_smul _ hc.aemeasurable,
      Measure.map_smul _ hc.aemeasurable, map_eq_dirac_of_ae_eq hc hρ₁,
      map_eq_dirac_of_ae_eq hc hρ₂]
  have hmap : μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂ := by
    rw [hmap_sum, twoPointMixtureMeasure_def]
  have hcond₁ := condInputKernel_twoPoint_atom hc h₁₂.ne hp₁_pos hμ hmap_sum hρ₁ hρ₂
  have hcond₂ := condInputKernel_twoPoint_atom hc h₁₂.ne.symm hp₂_pos
    (hμ.trans (add_comm _ _)) (hmap_sum.trans (add_comm _ _)) hρ₂ hρ₁
  exact ⟨hmap, hcond₁, hcond₂⟩

/-- Invariance of composed channel mutual information under $\nu$-a.e. agreement of the inner
kernel: if $\eta_1(\xi) = \eta_2(\xi)$ for $\nu$-almost every $\xi$, then
$I(\nu, \alpha \circ_k \eta_1) = I(\nu, \alpha \circ_k \eta_2)$. -/
theorem channelMutualInfo_comp_congr_ae {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {ν : Measure A} (α : Kernel B C) [IsSFiniteKernel α]
    {η₁ η₂ : Kernel A B} [IsSFiniteKernel η₁] [IsSFiniteKernel η₂]
    (hae : ∀ᵐ ξ ∂ν, η₁ ξ = η₂ ξ) :
    channelMutualInfo ν (α ∘ₖ η₁) = channelMutualInfo ν (α ∘ₖ η₂) := by
  rw [channelMutualInfo_def, channelMutualInfo_def]
  congr 1
  refine Measure.compProd_congr ?_
  filter_upwards [hae] with ξ hξ
  rw [Kernel.comp_apply, Kernel.comp_apply, hξ]

end PushforwardLaws

section Specializations

variable {H X Y : Type*} [MeasurableSpace H]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

omit [StandardBorelSpace Y] in
/-- When a probability measure $\rho$ on $X$ is supported $\rho$-almost everywhere on an optimal
slice set $\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi_0)$, its sliced conditional mutual information
at $\xi_0$ equals `condStateMutualInfo νH κ ρ`. -/
theorem condStateSliceMutualInfo_eq_condStateMutualInfo_of_ae_mem_optSliceSet
    (νH : Measure H) (κ : Kernel (H × X) Y)
    {S : Set X} {e c : X → ℝ} (hc : Measurable c) {ρ : Measure X} [IsProbabilityMeasure ρ]
    {ξ₀ : ℝ} (hsupp : ∀ᵐ x ∂ρ, x ∈ optSliceSet S e c ξ₀) :
    condStateSliceMutualInfo νH κ c ρ ξ₀ = condStateMutualInfo νH κ ρ := by
  rw [condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel,
    condInputKernel_apply_of_map_eq_dirac hc (map_eq_dirac_of_ae_mem_optSliceSet hc hsupp)]

/-- Under a deterministic Dirac cost law $\mu \circ c^{-1} = \delta_{\xi_0}$, the rate functional
reduces to $T^{-1} I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_0,
\mathbf{H}_{\mathrm{c}})$. -/
theorem commRateFunctional_of_map_eq_dirac {T : ℕ} (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₀ : ℝ}
    (hmap : μ.map c = Measure.dirac ξ₀) :
    commRateFunctional T νH κ μ =
      (T : ℝ≥0∞)⁻¹ * condStateSliceMutualInfo νH κ c μ ξ₀ := by
  rw [commRateFunctional_def, condStateMutualInfo_of_map_eq_dirac νH κ hc hmap]

/-- Direct slice-rate reduction in `ℝ≥0∞` for any distribution supported almost everywhere on
$\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi_0)$. -/
theorem commRateFunctional_of_ae_mem_optSliceSet {T : ℕ} (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {S : Set X} {e c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₀ : ℝ}
    (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c ξ₀) :
    commRateFunctional T νH κ μ =
      (T : ℝ≥0∞)⁻¹ * condStateSliceMutualInfo νH κ c μ ξ₀ :=
  commRateFunctional_of_map_eq_dirac νH κ hc (map_eq_dirac_of_ae_mem_optSliceSet hc hsupp)

/-- Under a two-point cost distribution $\mu \circ c^{-1} = p_1 \delta_{\xi_1} + p_2
\delta_{\xi_2}$, the extended-real rate decomposes as
$T^{-1}[I(\mathbf{Y}_{\mathrm{c}}; c(\mathbf{X}) \mid \mathbf{H}_{\mathrm{c}}) +
p_1 I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_1, \mathbf{H}_{\mathrm{c}}) +
p_2 I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_2,
\mathbf{H}_{\mathrm{c}})]$. -/
theorem commRateFunctional_of_map_eq_twoPoint {T : ℕ} (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₁ ξ₂ C : ℝ}
    (hmap : μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂) :
    commRateFunctional T νH κ μ =
      (T : ℝ≥0∞)⁻¹ * (condStateCostMutualInfo νH κ c μ +
        ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₁ +
        ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₂) := by
  rw [commRateFunctional_def, condStateMutualInfo_of_map_eq_twoPoint νH κ hc hmap]

/-- Finite `.toReal` bridge for the two-point rate decomposition when $0 < T$,
$\xi_1 \le C \le \xi_2$ with $\xi_1 < \xi_2$, and all three mutual information terms are finite. -/
theorem commRateFunctional_toReal_of_map_eq_twoPoint {T : ℕ} (hT : 0 < T) (νH : Measure H)
    [SFinite νH] (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {c : X → ℝ} (hc : Measurable c)
    {μ : Measure X} [IsProbabilityMeasure μ] {ξ₁ ξ₂ C : ℝ}
    (h₁₂ : ξ₁ < ξ₂) (h₁C : ξ₁ ≤ C) (hC₂ : C ≤ ξ₂)
    (hmap : μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂)
    (hfin_cost : condStateCostMutualInfo νH κ c μ ≠ ∞)
    (hfin₁ : condStateSliceMutualInfo νH κ c μ ξ₁ ≠ ∞)
    (hfin₂ : condStateSliceMutualInfo νH κ c μ ξ₂ ≠ ∞) :
    (commRateFunctional T νH κ μ).toReal =
      (T : ℝ)⁻¹ * ((condStateCostMutualInfo νH κ c μ).toReal +
        twoPointWeight₁ ξ₁ ξ₂ C * (condStateSliceMutualInfo νH κ c μ ξ₁).toReal +
        twoPointWeight₂ ξ₁ ξ₂ C * (condStateSliceMutualInfo νH κ c μ ξ₂).toReal) := by
  have hw₁ := twoPointWeight₁_nonneg h₁₂ hC₂
  have hw₂ := twoPointWeight₂_nonneg h₁₂ h₁C
  have hm₁ : ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₁ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁
  have hm₂ : ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₂ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂
  have hfin_tot : condStateMutualInfo νH κ μ ≠ ∞ := by
    rw [condStateMutualInfo_of_map_eq_twoPoint νH κ hc hmap]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin_cost, hm₁⟩, hm₂⟩
  rw [commRateFunctional_toReal hT νH κ μ hfin_tot,
    condStateMutualInfo_of_map_eq_twoPoint νH κ hc hmap,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_cost, hm₁⟩) hm₂,
    ENNReal.toReal_add hfin_cost hm₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

/-- Under a two-point supporting tangent with `0 < mu`, `-e x ≤ lam + mu * c x` on $S$, and
contact set `{ξ₁, ξ₂}` ($\xi_1 < \xi_2$), every sensing-optimal distribution `μ` on $S$ has cost
law $p_1 \delta_{\xi_1} + p_2 \delta_{\xi_2}$ and decomposed communication rate. -/
theorem commRateFunctional_of_isSensingOptimalDist_twoPoint {T : ℕ} (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ] {S : Set X} {e c : X → ℝ} (hc : Measurable c)
    {C lam mu ξ₁ ξ₂ : ℝ} {μ₀ μ : Measure X} [IsProbabilityMeasure μ]
    (hmu : 0 < mu) (h₁₂ : ξ₁ < ξ₂) (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x)
    (hfeas₀ : IsSensingCostFeasible S e c C μ₀)
    (hval₀ : expectedSensingMetric e μ₀ ≤ -(lam + mu * C))
    (hcontact_eq : tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu =
      ({ξ₁, ξ₂} : Set ℝ))
    (hopt : IsSensingOptimalDist S e c C μ) :
    μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂ ∧
      commRateFunctional T νH κ μ =
        (T : ℝ≥0∞)⁻¹ * (condStateCostMutualInfo νH κ c μ +
          ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₁ +
          ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) * condStateSliceMutualInfo νH κ c μ ξ₂) := by
  obtain ⟨_, hcomp, hae⟩ :=
    ae_mem_tangentContactSet_of_isSensingOptimalDist hmu.le hupper hfeas₀ hval₀ hopt
  have hmean : expectedResourceCost c μ = C := by
    rcases mul_eq_zero.mp hcomp with hmu0 | hsub0
    · exact absurd hmu0 hmu.ne'
    · exact sub_eq_zero.mp hsub0
  have hsupp : ∀ᵐ x ∂μ, c x = ξ₁ ∨ c x = ξ₂ := by
    filter_upwards [hae] with x hx
    have hmem := hx.2.2.1
    rwa [hcontact_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  obtain ⟨hmap, _, _⟩ := map_eq_twoPointMixtureMeasure_of_ae_mem_pair hc h₁₂ hmean hsupp
  exact ⟨hmap, commRateFunctional_of_map_eq_twoPoint νH κ hc hmap⟩

end Specializations

section RateCharacterizations

/-- **Case 1 ($C \in \widetilde{\mathcal{G}}$) general slice characterization**: whenever
$C \in \widetilde{\mathcal{G}}$ and every sensing-optimal distribution on $S$ under budget $C$
is supported a.e. on $\mathcal{S}_{\mathrm{opt}}(S, e, c, C)$, `sensingOptimalRate` equals the
supremum of $T^{-1} I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid \mathbf{H}_{\mathrm{c}})$ over
all probability measures supported a.e. on $\mathcal{S}_{\mathrm{opt}}(S, e, c, C)$. -/
theorem sensingOptimalRate_eq_sSup_slice_of_mem_scalarizedDomain {H X Y : Type*}
    [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℕ} (νH : Measure H) (κ : Kernel (H × X) Y)
    {S : Set X} {e c : X → ℝ} {C : ℝ}
    (hC : C ∈ scalarizedDomain S e c)
    (huniq : ∀ μ : Measure X, IsSensingOptimalDist S e c C μ →
      ∀ᵐ x ∂μ, x ∈ optSliceSet S e c C) :
    sensingOptimalRate T S e c C νH κ =
      sSup {r : ℝ≥0∞ | ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        (∀ᵐ x ∂ρ, x ∈ optSliceSet S e c C) ∧
        r = (T : ℝ≥0∞)⁻¹ * condStateMutualInfo νH κ ρ} := by
  rw [sensingOptimalRate_def]
  congr 1; ext r
  constructor
  · rintro ⟨μ, hopt, rfl⟩
    have hprob : IsProbabilityMeasure μ :=
      ((isSensingCostFeasible_iff S e c C μ).mp ((isSensingOptimalDist_iff S e c C μ).mp hopt).1).1
    exact ⟨μ, hprob, huniq μ hopt, rfl⟩
  · rintro ⟨ρ, hprob, hsupp, rfl⟩
    exact ⟨ρ, isSensingOptimalDist_of_mem_scalarizedDomain hC hprob hsupp, rfl⟩

/-- **Case 1 ($C \in \widetilde{\mathcal{G}}$) under contact-singleton uniqueness**: if $x_0 \in S$
minimizes $e + \mu c$ on $S$ ($\mu \ge 0$) with $c(x_0) = C$ and unique contact set $\{C\}$, then
`sensingOptimalRate` equals the supremum over probability measures supported a.e. on
$\mathcal{S}_{\mathrm{opt}}(S, e, c, C)$. -/
theorem sensingOptimalRate_eq_sSup_slice_of_contact_singleton {H X Y : Type*}
    [MeasurableSpace H] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {T : ℕ} (νH : Measure H) (κ : Kernel (H × X) Y)
    {S : Set X} {e c : X → ℝ} {C mu : ℝ} {x₀ : X}
    (hmu : 0 ≤ mu) (hopt₀ : IsScalarizedOpt S e c mu x₀) (hcx₀ : c x₀ = C)
    (huniq : tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c)
      (-e x₀ - mu * C) mu = {C}) :
    sensingOptimalRate T S e c C νH κ =
      sSup {r : ℝ≥0∞ | ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        (∀ᵐ x ∂ρ, x ∈ optSliceSet S e c C) ∧
        r = (T : ℝ≥0∞)⁻¹ * condStateMutualInfo νH κ ρ} := by
  have hx₀S : x₀ ∈ S := ((isScalarizedOpt_iff S e c mu x₀).mp hopt₀).1
  have hC : C ∈ scalarizedDomain S e c :=
    (mem_scalarizedDomain_iff S e c C).mpr ⟨x₀, hx₀S, hcx₀, mu, hmu, hopt₀⟩
  exact sensingOptimalRate_eq_sSup_slice_of_mem_scalarizedDomain νH κ hC
    fun _ hopt' ↦
      ae_mem_optSliceSet_of_isSensingOptimalDist_of_contact_singleton hmu hopt₀ hcx₀ huniq hopt'

/-- **Case 2 ($C \ge \max \widetilde{\mathcal{G}}$)**: if $x_{\max} \in S$ minimizes $e$
unconstrained on $S$ with $c(x_{\max}) = \max \widetilde{\mathcal{G}} \le C$ and $\tilde{g}$ is
strictly antitone on $\widetilde{\mathcal{G}}$, then `sensingOptimalRate` equals the supremum over
probability measures supported a.e. on $\mathcal{S}_{\mathrm{opt}}(S, e, c, c(x_{\max}))$. -/
theorem sensingOptimalRate_eq_sSup_slice_of_ge_max {H X Y : Type*}
    [MeasurableSpace H] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {T : ℕ} (νH : Measure H) (κ : Kernel (H × X) Y)
    {S : Set X} {e c : X → ℝ} {C : ℝ} {x_max : X}
    (hopt_max : IsScalarizedOpt S e c 0 x_max) (hC : c x_max ≤ C)
    (hmax : IsGreatest (scalarizedDomain S e c) (c x_max))
    (hstrict : StrictAntiOn (paretoFrontFn S e c) (scalarizedDomain S e c)) :
    sensingOptimalRate T S e c C νH κ =
      sSup {r : ℝ≥0∞ | ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        (∀ᵐ x ∂ρ, x ∈ optSliceSet S e c (c x_max)) ∧
        r = (T : ℝ≥0∞)⁻¹ * condStateMutualInfo νH κ ρ} := by
  rw [sensingOptimalRate_def]
  congr 1; ext r
  constructor
  · rintro ⟨μ, hopt, rfl⟩
    have hprob : IsProbabilityMeasure μ :=
      ((isSensingCostFeasible_iff S e c C μ).mp ((isSensingOptimalDist_iff S e c C μ).mp hopt).1).1
    exact ⟨μ, hprob,
      ae_mem_optSliceSet_of_isSensingOptimalDist_of_ge_max hopt_max hC hmax hstrict hopt, rfl⟩
  · rintro ⟨ρ, hprob, hsupp, rfl⟩
    exact ⟨ρ, isSensingOptimalDist_of_ge_max_scalarizedDomain hopt_max hC hprob hsupp, rfl⟩

/-- Compact-domain corollary for Case 2 ($C \ge \max \widetilde{\mathcal{G}}$): under
`IsCompact S`, `S.Nonempty`, continuity of $e, c$ on $S$, and strict antitonicity of $\tilde{g}$,
`sensingOptimalRate` reduces to the slice supremum at $\xi_{\max} = \max \widetilde{\mathcal{G}}$.
-/
theorem sensingOptimalRate_eq_sSup_slice_of_isCompact_of_ge_max {H X Y : Type*}
    [MeasurableSpace H] [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y]
    {T : ℕ} (νH : Measure H) (κ : Kernel (H × X) Y)
    {S : Set X} {e c : X → ℝ} {C ξ_max : ℝ}
    (hS : IsCompact S) (hSne : S.Nonempty) (he : ContinuousOn e S) (hc : ContinuousOn c S)
    (hmax : IsGreatest (scalarizedDomain S e c) ξ_max) (hC : ξ_max ≤ C)
    (hstrict : StrictAntiOn (paretoFrontFn S e c) (scalarizedDomain S e c)) :
    sensingOptimalRate T S e c C νH κ =
      sSup {r : ℝ≥0∞ | ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        (∀ᵐ x ∂ρ, x ∈ optSliceSet S e c ξ_max) ∧
        r = (T : ℝ≥0∞)⁻¹ * condStateMutualInfo νH κ ρ} := by
  obtain ⟨x_max, _, hopt_max, hmax'⟩ :=
    exists_isGreatest_scalarizedDomain_of_isCompact hS hSne he hc
  have hξ : c x_max = ξ_max := hmax'.unique hmax
  subst hξ
  exact sensingOptimalRate_eq_sSup_slice_of_ge_max νH κ hopt_max hC hmax' hstrict

private lemma isProbabilityMeasure_ofReal_twoPointWeight_smul_add {X : Type*}
    [MeasurableSpace X] {ξ₁ ξ₂ C : ℝ} (h₁₂ : ξ₁ < ξ₂) (h₁C : ξ₁ ≤ C) (hC₂ : C ≤ ξ₂)
    {ρ₁ ρ₂ : Measure X} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    IsProbabilityMeasure
      (ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) • ρ₁ +
        ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) • ρ₂) := by
  constructor
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (twoPointWeight₁_nonneg h₁₂ hC₂) (twoPointWeight₂_nonneg h₁₂ h₁C),
    twoPointWeight₁_add_twoPointWeight₂ h₁₂.ne C, ENNReal.ofReal_one]

private lemma ae_of_dirac_smul_add_ne_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {p : α → Prop}
    (hae : ∀ᵐ ξ ∂ν, p ξ) {ξ₀ : α} (hpos : ν {ξ₀} ≠ 0) :
    p ξ₀ := by
  by_contra hnp
  exact hpos (nonpos_iff_eq_zero.mp ((measure_mono fun ξ hξ ↦ by
    rwa [Set.mem_singleton_iff.mp hξ]).trans_eq (ae_iff.mp hae)))

private lemma ae_mem_twoPoint_smul_add {X : Type*} [MeasurableSpace X]
    {a b : ℝ≥0∞} {ρ₁ ρ₂ : Measure X} {S : Set X}
    (h₁ : ∀ᵐ x ∂ρ₁, x ∈ S) (h₂ : ∀ᵐ x ∂ρ₂, x ∈ S) :
    ∀ᵐ x ∂(a • ρ₁ + b • ρ₂), x ∈ S := by
  rw [ae_iff]
  change (a • ρ₁ + b • ρ₂) Sᶜ = 0
  have h1 : ρ₁ Sᶜ = 0 := ae_iff.mp h₁
  have h2 : ρ₂ Sᶜ = 0 := ae_iff.mp h₂
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, mul_zero, mul_zero,
    add_zero]

private lemma ae_eq_of_map_eq_twoPoint {X : Type*} [MeasurableSpace X] {c : X → ℝ}
    {μ : Measure X} {ξ₁ ξ₂ C : ℝ}
    (hmap : μ.map c = twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂)
    {f g : ℝ → Measure X} (hf₁ : f ξ₁ = g ξ₁) (hf₂ : f ξ₂ = g ξ₂) :
    ∀ᵐ ξ ∂(μ.map c), f ξ = g ξ := by
  rw [ae_iff, hmap, twoPointMixtureMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply]
  have h1 : ξ₁ ∉ {ξ : ℝ | ¬f ξ = g ξ} := fun h ↦ h hf₁
  have h2 : ξ₂ ∉ {ξ : ℝ | ¬f ξ = g ξ} := fun h ↦ h hf₂
  simp [h1, h2]

/-- **Case 3 ($|\mathcal{S}[\tilde{g}, C]| = 2$) exact kernel characterization**: without assuming
compactness on $S$, under a strictly sloped supporting line $0 < \mu_0$ with
$-e(x) \le \lambda + \mu_0 c(x)$ on $S$ and two-point contact set
$\mathcal{S}[\tilde{g}, C] = \{\xi_1, \xi_2\}$ straddling $C$ ($\xi_1 < C < \xi_2$),
`sensingOptimalRate` equals the supremum over Markov conditional kernels $\eta \colon \mathbb{R}
\leadsto X$ supported on $\mathcal{S}_{\mathrm{opt}}(\xi_i)$ at $\xi_1, \xi_2$ of
$T^{-1}[I(\mathbf{Y}_{\mathrm{c}}; c(\mathbf{X}) \mid \mathbf{H}_{\mathrm{c}}) +
p_1 I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_1, \mathbf{H}_{\mathrm{c}}) +
p_2 I(\mathbf{Y}_{\mathrm{c}}; \mathbf{X} \mid c(\mathbf{X}) = \xi_2,
\mathbf{H}_{\mathrm{c}})]$. -/
theorem sensingOptimalRate_eq_sSup_twoPoint_kernel {H X Y : Type*}
    [MeasurableSpace H]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {T : ℕ} (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ]
    {S : Set X} {e c : X → ℝ} (hc : Measurable c)
    {C lam mu ξ₁ ξ₂ : ℝ} (hmu : 0 < mu) (h₁C : ξ₁ < C) (hC₂ : C < ξ₂)
    (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x)
    (hcontact_eq : tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu =
      ({ξ₁, ξ₂} : Set ℝ)) :
    sensingOptimalRate T S e c C νH κ =
      sSup {r : ℝ≥0∞ | ∃ η : Kernel ℝ X, IsMarkovKernel η ∧
        (∀ᵐ x ∂(η ξ₁), x ∈ optSliceSet S e c ξ₁) ∧
        (∀ᵐ x ∂(η ξ₂), x ∈ optSliceSet S e c ξ₂) ∧
        r = (T : ℝ≥0∞)⁻¹ *
          ((∫⁻ h, channelMutualInfo (twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂)
              ((Kernel.sectR κ h) ∘ₖ η) ∂νH) +
            ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) * condStateMutualInfo νH κ (η ξ₁) +
            ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) * condStateMutualInfo νH κ (η ξ₂))} := by
  have h₁₂ : ξ₁ < ξ₂ := h₁C.trans hC₂
  have hne : ξ₁ ≠ ξ₂ := h₁₂.ne
  have hmem₁ : ξ₁ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu := by
    rw [hcontact_eq]; exact Or.inl rfl
  have hmem₂ : ξ₂ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu := by
    rw [hcontact_eq]; exact Or.inr rfl
  obtain ⟨hdom₁, hline₁⟩ := (mem_tangentContactSet_iff _ _ _ _ _).mp hmem₁
  obtain ⟨hdom₂, hline₂⟩ := (mem_tangentContactSet_iff _ _ _ _ _).mp hmem₂
  rcases (mem_scalarizedDomain_iff S e c ξ₁).mp hdom₁ with ⟨x₁, hx₁S, hcx₁, _, _, hopt₁⟩
  rcases (mem_scalarizedDomain_iff S e c ξ₂).mp hdom₂ with ⟨x₂, hx₂S, hcx₂, _, _, hopt₂⟩
  have hcon₁ : -e x₁ = lam + mu * ξ₁ := by
    have hpf := paretoFrontFn_eq_of_isScalarizedOpt hopt₁
    rw [hcx₁] at hpf; linarith
  have hcon₂ : -e x₂ = lam + mu * ξ₂ := by
    have hpf := paretoFrontFn_eq_of_isScalarizedOpt hopt₂
    rw [hcx₂] at hpf; linarith
  obtain ⟨_, _, _, hval₀, hopt₀⟩ := isSensingOptimalDist_twoPoint_mixture h₁₂ h₁C.le hC₂.le
    hx₁S hx₂S hcx₁ hcx₂ hmu.le hupper hcon₁ hcon₂
  have hfeas₀ := ((isSensingOptimalDist_iff S e c C _).mp hopt₀).1
  let p₁ : ℝ := twoPointWeight₁ ξ₁ ξ₂ C
  let p₂ : ℝ := twoPointWeight₂ ξ₁ ξ₂ C
  have hp₁_pos : 0 < p₁ := by
    rw [show p₁ = twoPointWeight₁ ξ₁ ξ₂ C from rfl, twoPointWeight₁_def]
    exact div_pos (sub_pos.mpr hC₂) (sub_pos.mpr h₁₂)
  have hp₂_pos : 0 < p₂ := by
    rw [show p₂ = twoPointWeight₂ ξ₁ ξ₂ C from rfl, twoPointWeight₂_def]
    exact div_pos (sub_pos.mpr h₁C) (sub_pos.mpr h₁₂)
  rw [sensingOptimalRate_def]
  congr 1; ext r
  constructor
  · rintro ⟨μ, hopt, rfl⟩
    have : IsProbabilityMeasure μ :=
      ((isSensingCostFeasible_iff S e c C μ).mp ((isSensingOptimalDist_iff S e c C μ).mp hopt).1).1
    obtain ⟨_, _, hae⟩ :=
      ae_mem_tangentContactSet_of_isSensingOptimalDist hmu.le hupper hfeas₀ hval₀.le hopt
    obtain ⟨hmap, hrate⟩ := commRateFunctional_of_isSensingOptimalDist_twoPoint (T := T)
      νH κ hc hmu h₁₂ hupper hfeas₀ hval₀.le hcontact_eq hopt
    have hslice_ae := ae_condInputKernel_mem_optSliceSet hc (hae.mono fun _ hx ↦ hx.2.2.2)
    have hmass₁ : (μ.map c) {ξ₁} ≠ 0 := by
      rw [hmap, twoPointMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
        Set.indicator_of_notMem hne.symm, Pi.one_apply, mul_one, mul_zero, add_zero]
      exact (ENNReal.ofReal_pos.mpr hp₁_pos).ne'
    have hmass₂ : (μ.map c) {ξ₂} ≠ 0 := by
      rw [hmap, twoPointMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hne,
        Set.indicator_of_mem rfl, Pi.one_apply, mul_zero, zero_add, mul_one]
      exact (ENNReal.ofReal_pos.mpr hp₂_pos).ne'
    refine ⟨condInputKernel c μ, inferInstance,
      ae_of_dirac_smul_add_ne_zero hslice_ae hmass₁,
      ae_of_dirac_smul_add_ne_zero hslice_ae hmass₂, ?_⟩
    rw [hrate, condStateCostMutualInfo_def, hmap,
      condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel,
      condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel]
  · rintro ⟨η, hη, hη₁, hη₂, rfl⟩
    let μ : Measure X := ENNReal.ofReal p₁ • η ξ₁ + ENNReal.ofReal p₂ • η ξ₂
    have hprob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_ofReal_twoPointWeight_smul_add h₁₂ h₁C.le hC₂.le
    have hc₁ : ∀ᵐ x ∂(η ξ₁), c x = ξ₁ :=
      hη₁.mono fun x hx ↦ ((mem_optSliceSet_iff S e c ξ₁ x).mp hx).2.1
    have hc₂ : ∀ᵐ x ∂(η ξ₂), c x = ξ₂ :=
      hη₂.mono fun x hx ↦ ((mem_optSliceSet_iff S e c ξ₂ x).mp hx).2.1
    have hS : ∀ᵐ x ∂μ, x ∈ S := ae_mem_twoPoint_smul_add
      (hη₁.mono fun x hx ↦ ((mem_optSliceSet_iff S e c ξ₁ x).mp hx).1)
      (hη₂.mono fun x hx ↦ ((mem_optSliceSet_iff S e c ξ₂ x).mp hx).1)
    obtain ⟨he₁, hci₁⟩ := integrable_of_ae_mem_optSliceSet (hη.isProbabilityMeasure ξ₁) hη₁
    obtain ⟨he₂, hci₂⟩ := integrable_of_ae_mem_optSliceSet (hη.isProbabilityMeasure ξ₂) hη₂
    have he : Integrable e μ := integrable_add_measure.mpr
      ⟨he₁.smul_measure ENNReal.ofReal_ne_top, he₂.smul_measure ENNReal.ofReal_ne_top⟩
    have hc_int : Integrable c μ := integrable_add_measure.mpr
      ⟨hci₁.smul_measure ENNReal.ofReal_ne_top, hci₂.smul_measure ENNReal.ofReal_ne_top⟩
    have hmean : expectedResourceCost c μ = C := by
      rw [expectedResourceCost_def, integral_add_measure
          (hci₁.smul_measure ENNReal.ofReal_ne_top) (hci₂.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal hp₁_pos.le, ENNReal.toReal_ofReal hp₂_pos.le,
        ← expectedResourceCost_def, ← expectedResourceCost_def,
        expectedResourceCost_eq_of_ae_mem_optSliceSet (hη.isProbabilityMeasure ξ₁) hη₁,
        expectedResourceCost_eq_of_ae_mem_optSliceSet (hη.isProbabilityMeasure ξ₂) hη₂]
      exact twoPointWeight₁_mul_add_twoPointWeight₂_mul hne C
    have hsensing : expectedSensingMetric e μ = -(lam + mu * C) := by
      rw [expectedSensingMetric_def, integral_add_measure
          (he₁.smul_measure ENNReal.ofReal_ne_top) (he₂.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal hp₁_pos.le, ENNReal.toReal_ofReal hp₂_pos.le,
        ← expectedSensingMetric_def, ← expectedSensingMetric_def,
        expectedSensingMetric_eq_of_ae_mem_optSliceSet (hη.isProbabilityMeasure ξ₁) hη₁,
        expectedSensingMetric_eq_of_ae_mem_optSliceSet (hη.isProbabilityMeasure ξ₂) hη₂]
      have hpf₁ : paretoFrontFn S e c ξ₁ = -(lam + mu * ξ₁) := by linarith
      have hpf₂ : paretoFrontFn S e c ξ₂ = -(lam + mu * ξ₂) := by linarith
      have hsumw := twoPointWeight₁_add_twoPointWeight₂ hne C
      have hmeanw := twoPointWeight₁_mul_add_twoPointWeight₂_mul hne C
      rw [hpf₁, hpf₂]
      calc p₁ * -(lam + mu * ξ₁) + p₂ * -(lam + mu * ξ₂)
          = -lam * (p₁ + p₂) - mu * (p₁ * ξ₁ + p₂ * ξ₂) := by ring
        _ = -(lam + mu * C) := by rw [hsumw, hmeanw]; ring
    have hfeas : IsSensingCostFeasible S e c C μ :=
      (isSensingCostFeasible_iff S e c C μ).mpr ⟨hprob, hS, he, hc_int, hmean.le⟩
    have hopt : IsSensingOptimalDist S e c C μ := by
      refine (isSensingOptimalDist_iff S e c C μ).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩
      rw [hsensing, ← hval₀]
      exact ((isSensingOptimalDist_iff S e c C _).mp hopt₀).2 μ' hμ'
    obtain ⟨hmap, hcond₁, hcond₂⟩ :=
      condInputKernel_apply_of_map_eq_twoPoint hc h₁C hC₂ hc₁ hc₂ rfl
    have hae_cond : ∀ᵐ ξ ∂(μ.map c), condInputKernel c μ ξ = η ξ :=
      ae_eq_of_map_eq_twoPoint hmap hcond₁ hcond₂
    have hcost_eq : condStateCostMutualInfo νH κ c μ =
        ∫⁻ h, channelMutualInfo (twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂)
          ((Kernel.sectR κ h) ∘ₖ η) ∂νH := by
      have : IsProbabilityMeasure (twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂) :=
        isProbabilityMeasure_twoPointMixtureMeasure h₁₂ h₁C.le hC₂.le ξ₁ ξ₂
      rw [condStateCostMutualInfo_def, hmap]
      exact lintegral_congr_ae (ae_of_all νH fun h ↦
        channelMutualInfo_comp_congr_ae (Kernel.sectR κ h) (hmap ▸ hae_cond))
    have hslice₁ : condStateSliceMutualInfo νH κ c μ ξ₁ = condStateMutualInfo νH κ (η ξ₁) := by
      rw [condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel, hcond₁]
    have hslice₂ : condStateSliceMutualInfo νH κ c μ ξ₂ = condStateMutualInfo νH κ (η ξ₂) := by
      rw [condStateSliceMutualInfo_eq_condStateMutualInfo_condInputKernel, hcond₂]
    refine ⟨μ, hopt, ?_⟩
    rw [commRateFunctional_of_map_eq_twoPoint νH κ hc hmap, hcost_eq, hslice₁, hslice₂]

private lemma not_ae_pos_of_integral_nonpos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf_int : Integrable f μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hint : (∫ x, f x ∂μ) ≤ 0) : False := by
  have hf_nn : (0 : X → ℝ) ≤ᵐ[μ] f := hf_pos.mono fun _ hx ↦ hx.le
  have hint_zero : (∫ x, f x ∂μ) = 0 := le_antisymm hint (integral_nonneg_of_ae hf_nn)
  have hae_zero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hint_zero
  obtain ⟨x, hx_pos, hx_zero⟩ := (hf_pos.and hae_zero).exists
  simp only [Pi.zero_apply] at hx_zero
  linarith

private lemma isSupportingLine_of_isSensingOptimalDist_isCompact {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {S : Set X} {e c : X → ℝ} {C ξ_max lam mu : ℝ}
    (hS : IsCompact S) (hSne : S.Nonempty) (he : ContinuousOn e S) (hc : ContinuousOn c S)
    (hmax : IsGreatest (scalarizedDomain S e c) ξ_max) (hC_lt : C < ξ_max)
    (hmu : 0 ≤ mu) (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x)
    {μ_opt : Measure X} (hopt_opt : IsSensingOptimalDist S e c C μ_opt)
    (hcomp_opt : mu * (expectedResourceCost c μ_opt - C) = 0)
    (hae_opt : ∀ᵐ x ∂μ_opt, x ∈ S ∧ -e x = lam + mu * c x ∧
      c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu ∧
      x ∈ optSliceSet S e c (c x)) :
    IsSupportingLine (paretoFrontFn S e c) (scalarizedDomain S e c) C lam mu := by
  refine (isSupportingLine_iff _ _ _ _ _).mpr ⟨hmu, ?_, ?_⟩
  · intro ξ hξ
    rcases (mem_scalarizedDomain_iff S e c ξ).mp hξ with ⟨x, hxS, rfl, _, _, hopt⟩
    rw [paretoFrontFn_eq_of_isScalarizedOpt hopt]
    exact hupper x hxS
  · obtain ⟨hprob_opt, _, _, hc_opt, hcost_opt⟩ := (isSensingCostFeasible_iff S e c C μ_opt).mp
      ((isSensingOptimalDist_iff S e c C μ_opt).mp hopt_opt).1
    have h_lower : ∃ ξ₁ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c)
        lam mu, ξ₁ ≤ C := by
      by_contra hnot; push Not at hnot
      have hint_le : (∫ x, (c x - C) ∂μ_opt) ≤ 0 := by
        change (∫ x, (c x - (fun _ ↦ C) x) ∂μ_opt) ≤ 0
        rw [integral_sub hc_opt (integrable_const C), integral_const, probReal_univ, one_smul,
          ← expectedResourceCost_def]
        linarith
      exact not_ae_pos_of_integral_nonpos (hc_opt.sub (integrable_const C))
        (hae_opt.mono fun x hx ↦ sub_pos.mpr (hnot (c x) hx.2.2.1)) hint_le
    have h_upper : ∃ ξ₂ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c)
        lam mu, C ≤ ξ₂ := by
      rcases eq_or_lt_of_le hmu with rfl | hmu_pos
      · obtain ⟨x_unc, hx_unc_S, hopt_unc, hmax_unc⟩ :=
          exists_isGreatest_scalarizedDomain_of_isCompact hS hSne he hc
        have hξ_eq : c x_unc = ξ_max := hmax_unc.unique hmax
        obtain ⟨y, hyS, hy_neg, _, _⟩ := hae_opt.exists
        have h_unc_le : e x_unc ≤ e y := by
          have h := ((isScalarizedOpt_iff S e c 0 x_unc).mp hopt_unc).2 y hyS
          rw [scalarizedObj_def, scalarizedObj_def, zero_mul, zero_mul, add_zero, add_zero] at h
          exact h
        have h_unc_up : -e x_unc ≤ lam := by
          simpa only [zero_mul, add_zero] using hupper x_unc hx_unc_S
        have h_unc_eq : -paretoFrontFn S e c (c x_unc) = lam + 0 * c x_unc := by
          rw [paretoFrontFn_eq_of_isScalarizedOpt hopt_unc, zero_mul, add_zero]; linarith
        exact ⟨c x_unc, (mem_tangentContactSet_iff _ _ _ _ _).mpr ⟨hmax_unc.1, h_unc_eq⟩,
          (hξ_eq ▸ hC_lt).le⟩
      · have hcost_eq : expectedResourceCost c μ_opt = C := by
          rcases mul_eq_zero.mp hcomp_opt with h0 | hsub0
          · exact absurd h0 hmu_pos.ne'
          · exact sub_eq_zero.mp hsub0
        by_contra hnot; push Not at hnot
        have hint_le : (∫ x, (C - c x) ∂μ_opt) ≤ 0 := by
          change (∫ x, ((fun _ ↦ C) x - c x) ∂μ_opt) ≤ 0
          rw [integral_sub (integrable_const C) hc_opt, integral_const, probReal_univ, one_smul,
            ← expectedResourceCost_def, hcost_eq, sub_self]
        exact not_ae_pos_of_integral_nonpos ((integrable_const C).sub hc_opt)
          (hae_opt.mono fun x hx ↦ sub_pos.mpr (hnot (c x) hx.2.2.1)) hint_le
    rcases h_lower with ⟨ξ₁, hξ₁, h₁C⟩
    rcases h_upper with ⟨ξ₂, hξ₂, hC₂⟩
    exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, h₁C, hC₂⟩

private lemma pair_contact_of_encard_two {D : Set ℝ} {g : ℝ → ℝ} {C lam mu : ℝ}
    (h_line : IsSupportingLine g D C lam mu) (hC : C ∉ tangentContactSet g D lam mu)
    (htwo : (tangentContactSet g D lam mu).encard = 2) :
    ∃ ξ₁ ξ₂ : ℝ, ξ₁ < C ∧ C < ξ₂ ∧ tangentContactSet g D lam mu = {ξ₁, ξ₂} := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, h₁C, hC₂⟩ :=
    exists_strict_contacts_of_not_mem_tangentContactSet h_line hC
  obtain ⟨a, b, _, heq⟩ := Set.encard_eq_two.mp htwo
  refine ⟨ξ₁, ξ₂, h₁C, hC₂, ?_⟩
  have h₁_mem : ξ₁ ∈ ({a, b} : Set ℝ) := heq ▸ hξ₁
  have h₂_mem : ξ₂ ∈ ({a, b} : Set ℝ) := heq ▸ hξ₂
  rw [heq]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁_mem h₂_mem ⊢
  rcases h₁_mem with rfl | rfl <;> rcases h₂_mem with h2 | h2
  · exact absurd h2 (h₁C.trans hC₂).ne.symm
  · subst h2; tauto
  · subst h2; tauto
  · exact absurd h2 (h₁C.trans hC₂).ne.symm

/-- Compact-domain + Slater corollary for Case 3 ($|\mathcal{S}[\tilde{g}, C]| = 2$): under
`IsCompact S`, continuity of $e, c$ on $S$, Slater regularity `∃ x ∈ S, c x < C`,
$C \notin \widetilde{\mathcal{G}}$, $C < \max \widetilde{\mathcal{G}}$, strict antitonicity of
$\tilde{g}$ on $\widetilde{\mathcal{G}}$, and two-point contact cardinality `encard = 2` for
supporting lines at $C$, `exists_dual_line_and_isSensingOptimalDist_of_isCompact` supplies a
strictly sloped dual line and unique contact pair $\{\xi_1, \xi_2\}$ ($\xi_1 < C < \xi_2$) on
which `sensingOptimalRate` reduces to the two-point kernel supremum. -/
theorem sensingOptimalRate_eq_sSup_twoPoint_kernel_of_isCompact {H X Y : Type*}
    [MeasurableSpace H]
    [TopologicalSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {T : ℕ} (νH : Measure H) [SFinite νH]
    (κ : Kernel (H × X) Y) [IsMarkovKernel κ]
    {S : Set X} {e c : X → ℝ} {C ξ_max : ℝ}
    (hS : IsCompact S) (he : ContinuousOn e S) (hc : ContinuousOn c S)
    (hc_meas : Measurable c) (hSlater : ∃ x ∈ S, c x < C)
    (hnotC : C ∉ scalarizedDomain S e c)
    (hmax : IsGreatest (scalarizedDomain S e c) ξ_max) (hC_lt : C < ξ_max)
    (hstrict : StrictAntiOn (paretoFrontFn S e c) (scalarizedDomain S e c))
    (htwo : ∀ lam mu : ℝ,
      IsSupportingLine (paretoFrontFn S e c) (scalarizedDomain S e c) C lam mu →
      (tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu).encard = 2) :
    ∃ ξ₁ ξ₂ : ℝ, ξ₁ < C ∧ C < ξ₂ ∧
      (∀ lam mu : ℝ,
        IsSupportingLine (paretoFrontFn S e c) (scalarizedDomain S e c) C lam mu →
        tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu =
          {ξ₁, ξ₂}) ∧
      sensingOptimalRate T S e c C νH κ =
        sSup {r : ℝ≥0∞ | ∃ η : Kernel ℝ X, IsMarkovKernel η ∧
          (∀ᵐ x ∂(η ξ₁), x ∈ optSliceSet S e c ξ₁) ∧
          (∀ᵐ x ∂(η ξ₂), x ∈ optSliceSet S e c ξ₂) ∧
          r = (T : ℝ≥0∞)⁻¹ *
            ((∫⁻ h, channelMutualInfo (twoPointMixtureMeasure ξ₁ ξ₂ C ξ₁ ξ₂)
                ((Kernel.sectR κ h) ∘ₖ η) ∂νH) +
              ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) * condStateMutualInfo νH κ (η ξ₁) +
              ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) * condStateMutualInfo νH κ (η ξ₂))} := by
  have hSne : S.Nonempty := by rcases hSlater with ⟨x, hxS, _⟩; exact ⟨x, hxS⟩
  obtain ⟨lam, mu, hmu_nn, hupper, ⟨μ_opt, hopt_opt, _, _⟩, hnec⟩ :=
    exists_dual_line_and_isSensingOptimalDist_of_isCompact hS he hc hSlater
  obtain ⟨_, hcomp_opt, hae_opt⟩ := hnec μ_opt hopt_opt
  have h_line := isSupportingLine_of_isSensingOptimalDist_isCompact hS hSne he hc hmax hC_lt
    hmu_nn hupper hopt_opt hcomp_opt hae_opt
  have hC_not_contact :
      C ∉ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu :=
    fun hmem ↦ hnotC ((mem_tangentContactSet_iff _ _ _ _ _).mp hmem).1
  obtain ⟨ξ₁, ξ₂, h₁C, hC₂, hcontact_eq⟩ :=
    pair_contact_of_encard_two h_line hC_not_contact (htwo lam mu h_line)
  have hmu_pos : 0 < mu := by
    refine lt_of_le_of_ne hmu_nn fun h0 ↦ ?_
    subst h0
    have h₁_mem : ξ₁ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam 0 := by
      rw [hcontact_eq]; exact Or.inl rfl
    have h₂_mem : ξ₂ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam 0 := by
      rw [hcontact_eq]; exact Or.inr rfl
    obtain ⟨hdom₁, h1⟩ := (mem_tangentContactSet_iff _ _ _ _ _).mp h₁_mem
    obtain ⟨hdom₂, h2⟩ := (mem_tangentContactSet_iff _ _ _ _ _).mp h₂_mem
    exact (hstrict hdom₁ hdom₂ (h₁C.trans hC₂)).ne' (by linarith)
  refine ⟨ξ₁, ξ₂, h₁C, hC₂, fun lam' mu' h_line' ↦ ?_,
    sensingOptimalRate_eq_sSup_twoPoint_kernel νH κ hc_meas hmu_pos h₁C hC₂ hupper hcontact_eq⟩
  rw [← (unique_supportingLine_of_not_mem h_line h_line' hC_not_contact).2.2, hcontact_eq]

end RateCharacterizations

end CommunicationRateOptimization

section NonVacuityWitness

/-- Concrete binary-channel witness for strict DRT rate loss ($R_{\mathrm{SC}} < R_{\max}$) and
the mutual information chain rule on `Set.univ`: on the noiseless binary channel
`Kernel.id : Kernel Bool Bool` with deterministic channel state `Measure.dirac ()`, cost
$c(\mathrm{false}) = 0$, $c(\mathrm{true}) = 1$, sensing metric $e = c$, and budget $C = 1/2$:
1. sensing optimality restricts $\mu$ to $\delta_{\mathrm{false}}$, yielding $R_{\mathrm{SC}} = 0$;
2. `uniformBoolMeasure` is budget-feasible with rate `ENNReal.ofReal (Real.log 2)` (`.toReal =
   Real.log 2`);
3. therefore $R_{\mathrm{SC}} < R_{\max}$ in both `ℝ≥0∞` and `.toReal`, and the mutual
   information chain rule decomposes `condStateMutualInfo` cleanly on `uniformBoolMeasure`. -/
theorem exists_strict_drt_rate_loss_witness :
    let e : Bool → ℝ := fun b ↦ if b then 1 else 0
    let c : Bool → ℝ := fun b ↦ if b then 1 else 0
    let νH : Measure Unit := Measure.dirac ()
    let κ : Kernel (Unit × Bool) Bool := Kernel.prodMkLeft Unit Kernel.id
    Measurable c ∧
      IsSensingOptimalDist Set.univ e c (1 / 2) (Measure.dirac false) ∧
      IsSensingCostFeasible Set.univ e c (1 / 2) uniformBoolMeasure ∧
      sensingOptimalRate 1 Set.univ e c (1 / 2) νH κ = 0 ∧
      unconstrainedRate 1 Set.univ e c (1 / 2) νH κ = ENNReal.ofReal (Real.log 2) ∧
      (unconstrainedRate 1 Set.univ e c (1 / 2) νH κ).toReal = Real.log 2 ∧
      sensingOptimalRate 1 Set.univ e c (1 / 2) νH κ <
        unconstrainedRate 1 Set.univ e c (1 / 2) νH κ ∧
      (sensingOptimalRate 1 Set.univ e c (1 / 2) νH κ).toReal <
        (unconstrainedRate 1 Set.univ e c (1 / 2) νH κ).toReal ∧
      condStateMutualInfo νH κ uniformBoolMeasure =
        condStateCostMutualInfo νH κ c uniformBoolMeasure +
          ∫⁻ ξ, condStateSliceMutualInfo νH κ c uniformBoolMeasure ξ
            ∂(uniformBoolMeasure.map c) := by
  intro e c νH κ
  have hc_meas : Measurable c := Measurable.of_discrete
  have hopt_dirac : IsSensingOptimalDist Set.univ e c (1 / 2) (Measure.dirac false) := by
    refine (isSensingOptimalDist_iff Set.univ e c (1 / 2) _).mpr
      ⟨isSensingCostFeasible_dirac Set.univ e c trivial (by simp [c]), fun μ' hμ' ↦ ?_⟩
    have : IsProbabilityMeasure μ' :=
      ((isSensingCostFeasible_iff Set.univ e c (1 / 2) μ').mp hμ').1
    rw [expectedSensingMetric_dirac, expectedSensingMetric_def]
    simp only [e]
    exact integral_nonneg fun b ↦ by cases b <;> norm_num
  have hint_unif : ∀ f : Bool → ℝ, Integrable f uniformBoolMeasure := fun f ↦ by
    rw [uniformBoolMeasure_eq_smul_dirac, integrable_add_measure]
    exact ⟨(integrable_dirac eNorm_lt_top).smul_measure (by simp),
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)⟩
  have hcost_unif : expectedResourceCost c uniformBoolMeasure = 1 / 2 := by
    rw [expectedResourceCost_def, uniformBoolMeasure_eq_smul_dirac, integral_add_measure,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    · norm_num [c]
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have hfeas_unif : IsSensingCostFeasible Set.univ e c (1 / 2) uniformBoolMeasure :=
    (isSensingCostFeasible_iff Set.univ e c (1 / 2) uniformBoolMeasure).mpr
      ⟨inferInstance, Filter.Eventually.of_forall fun _ ↦ trivial, hint_unif e, hint_unif c,
        hcost_unif.le⟩
  have hcond_id : ∀ μ : Measure Bool,
      condStateMutualInfo νH κ μ = channelMutualInfo μ Kernel.id := fun μ ↦ by
    rw [condStateMutualInfo_def, lintegral_dirac' () Measurable.of_discrete]; rfl
  have hrate_eq : ∀ μ : Measure Bool,
      commRateFunctional 1 νH κ μ = channelMutualInfo μ Kernel.id := fun μ ↦ by
    rw [commRateFunctional_def, hcond_id, Nat.cast_one, inv_one, one_mul]
  have hopt_eq_dirac : ∀ μ : Measure Bool,
      IsSensingOptimalDist Set.univ e c (1 / 2) μ → μ = Measure.dirac false := by
    intro μ hμ
    obtain ⟨hfeas, hmin⟩ := (isSensingOptimalDist_iff Set.univ e c (1 / 2) μ).mp hμ
    obtain ⟨hprob, _, he_int, _, _⟩ := (isSensingCostFeasible_iff Set.univ e c (1 / 2) μ).mp hfeas
    have he_le : expectedSensingMetric e μ ≤ 0 := by
      have h := hmin (Measure.dirac false)
        (((isSensingOptimalDist_iff Set.univ e c (1 / 2) _).mp hopt_dirac).1)
      rwa [expectedSensingMetric_dirac, show e false = 0 by simp [e]] at h
    have he_nonneg : ∀ b : Bool, 0 ≤ e b := fun b ↦ by cases b <;> norm_num [e]
    have he_zero : expectedSensingMetric e μ = 0 := by
      rw [expectedSensingMetric_def] at he_le ⊢
      exact le_antisymm he_le (integral_nonneg he_nonneg)
    have hae_zero : e =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg he_nonneg he_int).mp (expectedSensingMetric_def e μ ▸ he_zero)
    have htrue_zero : μ ({true} : Set Bool) = 0 := by
      refine nonpos_iff_eq_zero.mp ((measure_mono fun b hb ↦ ?_).trans_eq (ae_iff.mp hae_zero))
      simp only [Set.mem_singleton_iff] at hb; subst hb; simp [e]
    ext s hs
    rw [Measure.dirac_apply' _ hs]
    by_cases hf : false ∈ s
    · rw [Set.indicator_of_mem hf, Pi.one_apply]
      have hs_compl : sᶜ ⊆ ({true} : Set Bool) := fun b hb ↦ by
        cases b
        · exact absurd hf hb
        · rfl
      have hc_zero := nonpos_iff_eq_zero.mp ((measure_mono hs_compl).trans_eq htrue_zero)
      have huniv := measure_add_measure_compl (μ := μ) hs
      rwa [hc_zero, add_zero, measure_univ] at huniv
    · rw [Set.indicator_of_notMem hf]
      have hs_sub : s ⊆ ({true} : Set Bool) := fun b hb ↦ by
        cases b
        · exact absurd hb hf
        · rfl
      exact nonpos_iff_eq_zero.mp ((measure_mono hs_sub).trans_eq htrue_zero)
  have hsc_rate : sensingOptimalRate 1 Set.univ e c (1 / 2) νH κ = 0 := by
    rw [sensingOptimalRate_def]
    refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨μ, hμ, rfl⟩
    rw [hopt_eq_dirac μ hμ, hrate_eq, channelMutualInfo_dirac]
  have hunif_rate : commRateFunctional 1 νH κ uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
    rw [hrate_eq, channelMutualInfo_uniformBoolMeasure_id]
  have hmax_rate :
      unconstrainedRate 1 Set.univ e c (1 / 2) νH κ = ENNReal.ofReal (Real.log 2) := by
    rw [unconstrainedRate_def]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨uniformBoolMeasure, hfeas_unif, hunif_rate⟩)
    rintro _ ⟨μ, hμ, rfl⟩
    have hprob := ((isSensingCostFeasible_iff Set.univ e c (1 / 2) μ).mp hμ).1
    rw [hrate_eq, ← channelMutualInfo_uniformBoolMeasure_id]
    exact channelMutualInfo_id_le_uniformBoolMeasure μ
  have hmax_toReal : (unconstrainedRate 1 Set.univ e c (1 / 2) νH κ).toReal = Real.log 2 := by
    rw [hmax_rate, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
  have hlt_rate :
      sensingOptimalRate 1 Set.univ e c (1 / 2) νH κ <
        unconstrainedRate 1 Set.univ e c (1 / 2) νH κ := by
    rw [hsc_rate, hmax_rate, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  have hlt_toReal :
      (sensingOptimalRate 1 Set.univ e c (1 / 2) νH κ).toReal <
        (unconstrainedRate 1 Set.univ e c (1 / 2) νH κ).toReal := by
    rw [hsc_rate, hmax_toReal, ENNReal.toReal_zero]
    exact Real.log_pos one_lt_two
  exact ⟨hc_meas, hopt_dirac, hfeas_unif, hsc_rate, hmax_rate, hmax_toReal, hlt_rate, hlt_toReal,
    condStateMutualInfo_eq_cost_add_lintegral_cond νH κ uniformBoolMeasure c hc_meas⟩

end NonVacuityWitness

end Papers.arxiv_2308_14336
