module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13243.RegionalExpectationsII
public import Papers.arxiv_2301_13243.RegionalExpectationsIII
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Probability.HasLaw
import Papers.arxiv_2301_13243.RegionDoubleIntegrals

/-!
# Expected SNR Loss and Rate-Loss Upper Bound for Limited-Feedback RIS-NOMA

This module completes the formalization of Section III (`eq:eta_beta`), Section IV (`lemma_1`,
`lemma_2`, `theorem_1`), and Appendices A–C of Almasi and Jafarkhani (`arXiv:2301.13243v1`),
proving:

1. Moment-matching Beta shape parameters $r_1, r_2$ for the RVQ gain ratio
   $\eta = H_{2,Q} / H_2$.
2. Lemma 1 (`expected_snrLossPos_superRegionII_le`): upper bound on
   $\mathbb{E}[\Delta X_{\mathrm{II}}^+]$ across Subregions II.A–II.D, together with its
   specialization under $\eta \sim \mathrm{Beta}(r_1, r_2)$.
3. Lemma 2 (`expected_snrLossPos_superRegionIII_le`): upper bound on
   $\mathbb{E}[\Delta X_{\mathrm{III}}^+]$ across Subregions III.A–III.C.
4. Theorem 1 (`expected_snrLossPos_le` and `expected_rateLoss_le`): Jensen's inequality bound
   $\mathbb{E}[\Delta R] \le \log_2(1 + P \mathbb{E}[\Delta X^+])$ and closed-form upper bound on
   the average strong-user rate loss $\mathbb{E}[\Delta R]$.

## Main declarations

* `Papers.arxiv_2301_13243.betaShapeR1`, `Papers.arxiv_2301_13243.betaShapeR2`: moment-matching
  Beta distribution shape parameters for $\eta$.
* `Papers.arxiv_2301_13243.superRegionIIBound`,
  `Papers.arxiv_2301_13243.expected_snrLossPos_superRegionII_le`,
  `Papers.arxiv_2301_13243.expected_snrLossPos_superRegionII_beta_le`: Lemma 1.
* `Papers.arxiv_2301_13243.superRegionIIIBound`,
  `Papers.arxiv_2301_13243.expected_snrLossPos_superRegionIII_le`: Lemma 2.
* `Papers.arxiv_2301_13243.expected_snrLossPos_le`,
  `Papers.arxiv_2301_13243.expected_rateLoss_le_logb_one_add_mul_expected_snrLossPos`,
  `Papers.arxiv_2301_13243.expected_rateLoss_le`: Theorem 1.

## Source correspondence

* `main.tex`:
  - Section III (`\label{eq:eta_beta}`, lines 218–221): `betaShapeR1`, `betaShapeR2`.
  - Section IV (`\label{eq_delta_x}`, lines 237–240):
    `expected_rateLoss_le_logb_one_add_mul_expected_snrLossPos`.
  - Section IV.B (`\label{lemma_1}`, lines 265–274) and Appendices A–B (lines
    361–442): `superRegionIIBound`, `expected_snrLossPos_superRegionII_le`,
    `expected_snrLossPos_superRegionII_beta_le`.
  - Section IV.C (`\label{lemma_2}`, lines 278–288) and Appendix C (lines
    443–464): `superRegionIIIBound`, `expected_snrLossPos_superRegionIII_le`.
  - Section IV (`\label{theorem_1}`, lines
    295–311): `expected_snrLossPos_le`, `expected_rateLoss_le`.

## Formalization Notes

* `main.tex` (`arXiv:2301.13243v1`):
  1. Eqs. `\eqref{eq_rateloss}`–`\eqref{eq_delta_x}` (lines 231–240): raw $\Delta X$ can be negative
     under inaccurate user ordering; Theorem 1 holds using $\Delta X^+ = \max(\Delta X, 0)$.
  2. Eq. `\eqref{eq:DXII}` (line 271) and Eq. `\eqref{eq_XIID_new}` (line 384): integrating
     $\delta (H_2 / H_1) f_{H_1}$ yields $(\delta / L_1) \mathrm{E}_1(\delta / L_1)$, supplying the
     missing $1 / L_1$ factor.
  3. Eqs. `\eqref{eq:DXIII}`, `\eqref{DXIIIA_new}`, `\eqref{DXIIIB_new}`, and
     `\eqref{eq_DXIIICeta_new}` (lines 282–288, 448–463): the upper-tail constant is
     `constC12Repaired` rather than `constC12Paper`, and each upper-tail incomplete gamma bound
     retains the full Erlang polynomial $\sum_{k=0}^m u^k / k!$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real
open scoped ENNReal NNReal Topology

/-! ### Moment-Matching Beta Shape Parameters for RVQ Gain Ratio $\eta$ -/

/-- First Beta shape parameter $r_1 = \frac{\mu(1-\mu)}{v} \mu$ matched to mean
$\mu = \mathbb{E}[\eta]$ and variance $v = \mathbb{V}[\eta]$. -/
@[expose] def betaShapeR1 (μ v : ℝ) : ℝ :=
  (μ * (1 - μ) / v) * μ

/-- Unfolding lemma for `betaShapeR1`. -/
theorem betaShapeR1_def (μ v : ℝ) : betaShapeR1 μ v = (μ * (1 - μ) / v) * μ := rfl

/-- Second Beta shape parameter $r_2 = \frac{\mu(1-\mu)}{v} (1-\mu)$ matched to mean
$\mu = \mathbb{E}[\eta]$ and variance $v = \mathbb{V}[\eta]$. -/
@[expose] def betaShapeR2 (μ v : ℝ) : ℝ :=
  (μ * (1 - μ) / v) * (1 - μ)

/-- Unfolding lemma for `betaShapeR2`. -/
theorem betaShapeR2_def (μ v : ℝ) : betaShapeR2 μ v = (μ * (1 - μ) / v) * (1 - μ) := rfl

/-- Positivity of `betaShapeR1` for $\mu \in (0, 1)$ and $v > 0$. -/
theorem betaShapeR1_pos {μ v : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hv : 0 < v) :
    0 < betaShapeR1 μ v := by
  rw [betaShapeR1_def]
  have : 0 < 1 - μ := sub_pos.2 hμ1
  positivity

/-- Positivity of `betaShapeR2` for $\mu \in (0, 1)$ and $v > 0$. -/
theorem betaShapeR2_pos {μ v : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hv : 0 < v) :
    0 < betaShapeR2 μ v := by
  rw [betaShapeR2_def]
  have : 0 < 1 - μ := sub_pos.2 hμ1
  positivity

/-- Finiteness condition $r_1 > 1/2$ for $\mathbb{E}[1/\sqrt{\eta}]$ and
$\mathbb{E}[(1-\eta)/\sqrt{\eta}]$ when $0 < v < 2 \mu^2 (1 - \mu)$. -/
theorem betaShapeR1_gt_half_of_lt {μ v : ℝ} (hv : 0 < v)
    (hv_lt : v < 2 * μ ^ 2 * (1 - μ)) :
    1 / 2 < betaShapeR1 μ v := by
  rw [betaShapeR1_def, div_mul_eq_mul_div, lt_div_iff₀ hv]
  nlinarith

/-! ### Product Law Constructor and Triple-Measure Integration -/

private lemma prod_prod_map_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ1 : Measure α) (μ2 : Measure β) (μ3 : Measure γ)
    [SigmaFinite μ1] [SigmaFinite μ2] [SigmaFinite μ3] :
    μ1.prod (μ2.prod μ3) =
      ((μ1.prod μ2).prod μ3).map (fun p : (α × β) × γ ↦ (p.1.1, p.1.2, p.2)) := by
  have hφ : Measurable (fun p : (α × β) × γ ↦ (p.1.1, p.1.2, p.2)) := by fun_prop
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hφ (hs.prod ht)]
  have hpre : (fun p : (α × β) × γ ↦ (p.1.1, p.1.2, p.2)) ⁻¹' (s ×ˢ t) =
      {q : (α × β) × γ | (q.1.2, q.2) ∈ t ∧ q.1.1 ∈ s} := by
    ext ⟨⟨a, b⟩, c⟩; simp [and_comm]
  have hmset : MeasurableSet {q : (α × β) × γ | (q.1.2, q.2) ∈ t ∧ q.1.1 ∈ s} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) ht |>.inter
      ((measurable_fst.comp measurable_fst) hs)
  rw [hpre, Measure.prod_apply hmset, Measure.prod_apply ht]
  let k : (α × β) × γ → ℝ≥0∞ :=
    {q : (α × β) × γ | (q.1.2, q.2) ∈ t ∧ q.1.1 ∈ s}.indicator (fun _ ↦ 1)
  have hk : Measurable k := measurable_const.indicator hmset
  have hk_eq : ∀ x : α × β, μ3 (Prod.mk x ⁻¹' {q | (q.1.2, q.2) ∈ t ∧ q.1.1 ∈ s}) =
      ∫⁻ c : γ, k (x, c) ∂μ3 := fun x ↦ by
    have h1 := lintegral_indicator_const (μ := μ3) (measurable_prodMk_left (x := x) hmset) 1
    rw [one_mul] at h1
    exact h1.symm
  let k2 : β × γ → ℝ≥0∞ := t.indicator (fun _ ↦ 1)
  have hk2 : Measurable k2 := measurable_const.indicator ht
  have hk2_eq : ∀ b : β, μ3 (Prod.mk b ⁻¹' t) = ∫⁻ c : γ, k2 (b, c) ∂μ3 := fun b ↦ by
    have h1 := lintegral_indicator_const (μ := μ3) (measurable_prodMk_left (x := b) ht) 1
    rw [one_mul] at h1
    exact h1.symm
  simp_rw [hk_eq, hk2_eq]
  rw [lintegral_prod _ hk.lintegral_prod_right'.aemeasurable,
    mul_comm (μ1 s), ← lintegral_indicator_const hs]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha]
    refine lintegral_congr fun b ↦ lintegral_congr fun c ↦ ?_
    by_cases hbc : (b, c) ∈ t <;> simp [k, k2, ha, hbc]
  · rw [Set.indicator_of_notMem ha]
    have h0' : ∀ b c, k ((a, b), c) = 0 := fun b c ↦ by simp [k, ha]
    simp [h0']

/-- Joint law of the channel-gain and RVQ-efficiency triple $(H_1, H_2, \eta)$ from mutual
independence of $H_1$, $H_2$, and $\eta$. -/
theorem hasLaw_channelTriple_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H1 H2 η : Ω → ℝ} {μ1 μ2 μη : Measure ℝ}
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] [IsProbabilityMeasure μη]
    (hH1 : HasLaw H1 μ1 P) (hH2 : HasLaw H2 μ2 P) (hη : HasLaw η μη P)
    (hind12 : IndepFun H1 H2 P) (hind12η : IndepFun (fun ω ↦ (H1 ω, H2 ω)) η P) :
    HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω)) (μ1.prod (μ2.prod μη)) P := by
  have h12 : HasLaw (fun ω ↦ (H1 ω, H2 ω)) (μ1.prod μ2) P := hind12.hasLaw_prod hH1 hH2
  have h12_η : HasLaw (fun ω ↦ ((H1 ω, H2 ω), η ω)) ((μ1.prod μ2).prod μη) P :=
    hind12η.hasLaw_prod h12 hη
  have hassoc : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2)) := by fun_prop
  have hmap := (HasLaw.mk hassoc.aemeasurable rfl).comp h12_η
  rw [prod_prod_map_assoc μ1 μ2 μη]
  exact hmap

/-- Integrability of the positive-part normalized SNR loss $\Delta X^+$ on the channel-gain and
RVQ-efficiency probability space. -/
theorem integrable_snrLossPos {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {H1 H2 η : Ω → ℝ} {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) Pmeas) :
    Integrable (fun ω ↦ snrLossPos P eps (H1 ω) (H2 ω) (η ω * H2 ω)
      (uniformQuantizer B δ (H1 ω)) (uniformQuantizer B δ (η ω * H2 ω))) Pmeas := by
  have hφ : Integrable (fun p : ℝ × ℝ × ℝ ↦
      snrLossPos P eps p.1 p.2.1 (p.2.2 * p.2.1)
        (uniformQuantizer B δ p.1) (uniformQuantizer B δ (p.2.2 * p.2.1)))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) := by
    refine (integrable_dom_triple hN hNeven hL1 hL2 hLg μη).mono'
      (measurable_snrLossPos P eps B δ).aestronglyMeasurable ?_
    filter_upwards [ae_pos_triple hN hNeven L1 hL2 hLg hη_supp] with p ⟨hp1, hp2, _, hpη1⟩
    rw [Real.norm_of_nonneg (by rw [snrLossPos_def]; exact le_max_right _ _)]
    exact snrLossPos_le_two_mul_add hP heps hδ hB hp1.le (by positivity)
      (mul_le_of_le_one_left hp2.le hpη1)
  exact hlaw.integrable_comp hφ

private lemma integral_regional_triple_eq_eta {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    {reg : ℝ → ℝ → ℝ → Prop}
    (hreg : MeasurableSet {p : ℝ × ℝ × ℝ | reg p.1 p.2.1 (p.2.2 * p.2.1)}) :
    (∫ p : ℝ × ℝ × ℝ, regionalSnrLossPos reg P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
      ∂((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη))) =
      ∫ x : ℝ, (∫ p12 : ℝ × ℝ, regionalSnrLossPos reg P eps B δ p12.1 p12.2 (x * p12.2)
        ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) ∂μη := by
  have : IsProbabilityMeasure (expMeasure (1 / L1)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  let μ12 := (expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)
  let φ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.1.2, q.2)
  have hφ : Measurable φ := by fun_prop
  have hassoc : (expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη) =
      (μ12.prod μη).map φ :=
    prod_prod_map_assoc (expMeasure (1 / L1)) (risGainMeasure N L2 Lg) μη
  let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ regionalSnrLossPos reg P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  have hf_meas : Measurable f := measurable_regionalSnrLossPos P eps B δ hreg
  have hf_int : Integrable f ((μ12.prod μη).map φ) := by
    rw [← hassoc]
    exact integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp hreg
  have hf_comp_int : Integrable (f ∘ φ) (μ12.prod μη) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable hφ.aemeasurable).1 hf_int
  have hf_unc : Integrable (Function.uncurry fun x : ℝ × ℝ ↦ fun y : ℝ ↦ f (φ (x, y)))
      (μ12.prod μη) := hf_comp_int
  change ∫ p : ℝ × ℝ × ℝ, f p ∂((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) = _
  rw [hassoc, integral_map hφ.aemeasurable hf_meas.aestronglyMeasurable]
  change ∫ x : (ℝ × ℝ) × ℝ, (f ∘ φ) x ∂(μ12.prod μη) = _
  rw [integral_prod (f ∘ φ) hf_comp_int]
  dsimp only [Function.comp_apply]
  rw [integral_integral_swap hf_unc]

private lemma integrable_cond_regional_eta {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (P eps δ : ℝ) (B : ℕ)
    {μη : Measure ℝ}
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    {reg : ℝ → ℝ → ℝ → Prop}
    (hreg : MeasurableSet {p : ℝ × ℝ × ℝ | reg p.1 p.2.1 (p.2.2 * p.2.1)})
    {dom : ℝ → ℝ} (hdom_int : Integrable dom μη)
    (hdom_le : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (∫ p12 : ℝ × ℝ, regionalSnrLossPos reg P eps B δ p12.1 p12.2 (x * p12.2)
        ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) ≤ dom x) :
    Integrable (fun x : ℝ ↦ ∫ p12 : ℝ × ℝ,
      regionalSnrLossPos reg P eps B δ p12.1 p12.2 (x * p12.2)
        ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg))) μη := by
  have : IsProbabilityMeasure (expMeasure (1 / L1)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : IsFiniteMeasure (risGainMeasure N L2 Lg) :=
    isFiniteMeasure_risGainMeasure hN hNeven hL2 hLg
  have hmeas : StronglyMeasurable fun x : ℝ ↦ ∫ p12 : ℝ × ℝ,
      regionalSnrLossPos reg P eps B δ p12.1 p12.2 (x * p12.2)
        ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)) := by
    have hm : Measurable (Function.uncurry fun x : ℝ ↦ fun p12 : ℝ × ℝ ↦
        regionalSnrLossPos reg P eps B δ p12.1 p12.2 (x * p12.2)) := by
      have hemb : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.2.2, q.1)) := by fun_prop
      exact (measurable_regionalSnrLossPos P eps B δ hreg).comp hemb
    exact hm.stronglyMeasurable.integral_prod_right'
  refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
  have hnn : 0 ≤ ∫ p12 : ℝ × ℝ,
      regionalSnrLossPos reg P eps B δ p12.1 p12.2 (x * p12.2)
        ∂((expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)) :=
    integral_nonneg fun p12 ↦ regionalSnrLossPos_nonneg _ _ _ _ _ _ _ _
  rw [Real.norm_of_nonneg hnn]
  exact hdom_le x hx0 hx1

/-! ### Lemma 1: Upper Bound on $\mathbb{E}[\Delta X_{\mathrm{II}}^+]$ -/

/-- Closed-form upper bound for $\mathbb{E}[\Delta X_{\mathrm{II}}^+]$ in Lemma 1
(`\label{lemma_1}`, Eq. `\eqref{eq:DXII}`) parameterized by the three RVQ-efficiency moments
$e_1 = \mathbb{E}[(1 - \eta) / \sqrt{\eta}]$, $e_2 = \mathbb{E}[(1 - \eta) \sqrt{\eta}]$, and
$e_3 = \mathbb{E}[1 / \sqrt{\eta}]$. -/
@[expose] def superRegionIIBound (N : ℕ) (L1 L2 Lg δ : ℝ) (B : ℕ)
    (e_1sub_div_sqrt e_1sub_mul_sqrt e_inv_sqrt : ℝ) : ℝ :=
  let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
  (constC6' N L1 L2 Lg + constC7' N L1 L2 Lg) * Real.sqrt D * e_1sub_div_sqrt +
    constC7' N L1 L2 Lg * Real.sqrt D * e_1sub_mul_sqrt +
    ((constC9' N L1 L2 Lg + constC10' N L1 L2 Lg +
      (constC5' N L2 Lg / L1) * Real.expIntegralE1 (δ / L1)) * (δ * Real.sqrt D) +
      constC5' N L2 Lg * Real.sqrt (2 * δ)) * e_inv_sqrt

/-- Unfolding lemma for `superRegionIIBound`. -/
theorem superRegionIIBound_def (N : ℕ) (L1 L2 Lg δ : ℝ) (B : ℕ)
    (e_1sub_div_sqrt e_1sub_mul_sqrt e_inv_sqrt : ℝ) :
    superRegionIIBound N L1 L2 Lg δ B e_1sub_div_sqrt e_1sub_mul_sqrt e_inv_sqrt =
      let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
      (constC6' N L1 L2 Lg + constC7' N L1 L2 Lg) * Real.sqrt D * e_1sub_div_sqrt +
        constC7' N L1 L2 Lg * Real.sqrt D * e_1sub_mul_sqrt +
        ((constC9' N L1 L2 Lg + constC10' N L1 L2 Lg +
          (constC5' N L2 Lg / L1) * Real.expIntegralE1 (δ / L1)) * (δ * Real.sqrt D) +
          constC5' N L2 Lg * Real.sqrt (2 * δ)) * e_inv_sqrt := rfl

/-- Nonnegativity of `superRegionIIBound` when the moment expectations are nonnegative. -/
theorem superRegionIIBound_nonneg {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg δ : ℝ}
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg) (hδ : 0 < δ) (B : ℕ)
    {e1 e2 e3 : ℝ} (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3) :
    0 ≤ superRegionIIBound N L1 L2 Lg δ B e1 e2 e3 := by
  have := constC5'_pos hN hL2 hLg
  have := constC6'_pos hN hL1 hL2 hLg
  have := constC7'_pos hN hL1 hL2 hLg
  have := constC9'_pos hN hL1 hL2 hLg
  have := constC10'_pos hN hL1 hL2 hLg
  have := (Real.expIntegralE1_pos (div_pos hδ hL1)).le
  unfold superRegionIIBound
  positivity

/-- **Lemma 1** (`\label{lemma_1}`, Eq. `\eqref{eq:DXII}`, Appendices A–B): upper bound on the
expected positive-part normalized SNR loss $\mathbb{E}[\Delta X_{\mathrm{II}}^+]$ in Super
Region II for any RVQ gain-ratio law $\mu_\eta$ supported on $(0, 1]$ with finite moments
$\mathbb{E}[(1 - \eta)/\sqrt{\eta}]$, $\mathbb{E}[(1 - \eta)\sqrt{\eta}]$, and
$\mathbb{E}[1/\sqrt{\eta}]$. -/
theorem expected_snrLossPos_superRegionII_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {H1 H2 η : Ω → ℝ} {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    (hint_1sub_div : Integrable (fun x : ℝ ↦ (1 - x) / Real.sqrt x) μη)
    (hint_1sub_mul : Integrable (fun x : ℝ ↦ (1 - x) * Real.sqrt x) μη)
    (hint_inv : Integrable (fun x : ℝ ↦ 1 / Real.sqrt x) μη)
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) Pmeas) :
    (∫ ω : Ω, regionalSnrLossPos (SuperRegionII B δ) P eps B δ
        (H1 ω) (H2 ω) (η ω * H2 ω) ∂Pmeas)
      ≤ superRegionIIBound N L1 L2 Lg δ B
          (∫ x : ℝ, ((1 - x) / Real.sqrt x) ∂μη)
          (∫ x : ℝ, ((1 - x) * Real.sqrt x) ∂μη)
          (∫ x : ℝ, (1 / Real.sqrt x) ∂μη) := by
  let μtriple := (expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)
  let μ12 := (expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)
  set D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
  let fII : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (SuperRegionII B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  have hmeas_II : Measurable fII :=
    measurable_regionalSnrLossPos P eps B δ (measurableSet_superRegionII B δ)
  change ∫ ω : Ω, (fII ∘ fun ω ↦ (H1 ω, H2 ω, η ω)) ω ∂Pmeas ≤ _
  rw [hlaw.integral_comp hmeas_II.aestronglyMeasurable]
  dsimp only [fII]
  have hae_decomp : (fun p : ℝ × ℝ × ℝ ↦
      regionalSnrLossPos (SuperRegionII B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1))
      =ᶠ[ae μtriple]
      fun p : ℝ × ℝ × ℝ ↦
        regionalSnrLossPos (RegionIIA B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) +
        regionalSnrLossPos (RegionIIB B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) +
        regionalSnrLossPos (RegionIIC B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) +
        regionalSnrLossPos (RegionIID B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) := by
    filter_upwards [ae_pos_triple hN hNeven L1 hL2 hLg hη_supp] with p ⟨hp1, hp2, _, hpη1⟩
    exact regionalSnrLossPos_superRegionII_eq P eps hp1.le
      (mul_le_of_le_one_left hp2.le hpη1) hδ hB
  let fA : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIIA B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  let fB : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIIB B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  let fC : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIIC B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  let fD : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIID B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  have hIntA : Integrable fA μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIA B δ)
  have hIntB : Integrable fB μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIB B δ)
  have hIntC : Integrable fC μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIC B δ)
  have hIntD : Integrable fD μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIID B δ)
  rw [integral_congr_ae hae_decomp]
  have hIntAB : Integrable (fun p : ℝ × ℝ × ℝ ↦ fA p + fB p) μtriple := hIntA.add hIntB
  have hIntABC : Integrable (fun p : ℝ × ℝ × ℝ ↦ fA p + fB p + fC p) μtriple := hIntAB.add hIntC
  change ∫ p : ℝ × ℝ × ℝ, (fA p + fB p + fC p + fD p) ∂μtriple ≤ _
  rw [integral_add hIntABC hIntD, integral_add hIntAB hIntC, integral_add hIntA hIntB]
  dsimp only [fA, fB, fC, fD, μtriple]
  rw [integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIA B δ),
    integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIB B δ),
    integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIC B δ),
    integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIID B δ)]
  let dA : ℝ → ℝ := fun x ↦
    (constC6' N L1 L2 Lg * Real.sqrt D) * ((1 - x) / Real.sqrt x) +
      (constC9' N L1 L2 Lg * (δ * Real.sqrt D)) * (1 / Real.sqrt x)
  let dB : ℝ → ℝ := fun x ↦
    (constC7' N L1 L2 Lg * Real.sqrt D) * ((1 - x) / Real.sqrt x)
  let dC : ℝ → ℝ := fun x ↦
    (constC10' N L1 L2 Lg * (δ * Real.sqrt D) + constC5' N L2 Lg * Real.sqrt (2 * δ)) *
      (1 / Real.sqrt x)
  let dD : ℝ → ℝ := fun x ↦
    (constC7' N L1 L2 Lg * Real.sqrt D) * ((1 - x) * Real.sqrt x) +
      ((constC5' N L2 Lg / L1) * (δ * Real.sqrt D * Real.expIntegralE1 (δ / L1))) *
        (1 / Real.sqrt x)
  have hdA_int : Integrable dA μη :=
    (hint_1sub_div.const_mul _).add (hint_inv.const_mul _)
  have hdB_int : Integrable dB μη := hint_1sub_div.const_mul _
  have hdC_int : Integrable dC μη := hint_inv.const_mul _
  have hdD_int : Integrable dD μη :=
    (hint_1sub_mul.const_mul _).add (hint_inv.const_mul _)
  have hleA : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIIA B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤
      ∫ x : ℝ, dA x ∂μη := by
    refine integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIIA B δ) hdA_int fun x hx0 hx1 ↦
        (regionIIA_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
          (by dsimp only [dA, D]; ring))
      hdA_int ?_
    filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
    exact (regionIIA_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
      (by dsimp only [dA, D]; ring)
  have hleB : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIIB B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤
      ∫ x : ℝ, dB x ∂μη := by
    refine integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIIB B δ) hdB_int fun x hx0 hx1 ↦
        (regionIIB_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
          (by dsimp only [dB, D]; ring))
      hdB_int ?_
    filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
    exact (regionIIB_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
      (by dsimp only [dB, D]; ring)
  have hleC : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIIC B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤
      ∫ x : ℝ, dC x ∂μη := by
    refine integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIIC B δ) hdC_int fun x hx0 hx1 ↦
        (regionIIC_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
          (by dsimp only [dC, D]; ring))
      hdC_int ?_
    filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
    exact (regionIIC_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
      (by dsimp only [dC, D]; ring)
  have hleD : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIID B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤
      ∫ x : ℝ, dD x ∂μη := by
    refine integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIID B δ) hdD_int fun x hx0 hx1 ↦
        (regionIID_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
          (by dsimp only [dD, D]; ring))
      hdD_int ?_
    filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
    exact (regionIID_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1).trans_eq
      (by dsimp only [dD, D]; ring)
  have hevalA : (∫ x : ℝ, dA x ∂μη) =
      (constC6' N L1 L2 Lg * Real.sqrt D) * (∫ x : ℝ, (1 - x) / Real.sqrt x ∂μη) +
        (constC9' N L1 L2 Lg * (δ * Real.sqrt D)) * (∫ x : ℝ, 1 / Real.sqrt x ∂μη) := by
    change ∫ x : ℝ, ((constC6' N L1 L2 Lg * Real.sqrt D) * ((1 - x) / Real.sqrt x) +
      (constC9' N L1 L2 Lg * (δ * Real.sqrt D)) * (1 / Real.sqrt x)) ∂μη = _
    rw [integral_add (hint_1sub_div.const_mul _) (hint_inv.const_mul _),
      integral_const_mul, integral_const_mul]
  have hevalB : (∫ x : ℝ, dB x ∂μη) =
      (constC7' N L1 L2 Lg * Real.sqrt D) * (∫ x : ℝ, (1 - x) / Real.sqrt x ∂μη) := by
    change ∫ x : ℝ, (constC7' N L1 L2 Lg * Real.sqrt D) * ((1 - x) / Real.sqrt x) ∂μη = _
    rw [integral_const_mul]
  have hevalC : (∫ x : ℝ, dC x ∂μη) =
      (constC10' N L1 L2 Lg * (δ * Real.sqrt D) + constC5' N L2 Lg * Real.sqrt (2 * δ)) *
        (∫ x : ℝ, 1 / Real.sqrt x ∂μη) := by
    change ∫ x : ℝ, (constC10' N L1 L2 Lg * (δ * Real.sqrt D) +
      constC5' N L2 Lg * Real.sqrt (2 * δ)) * (1 / Real.sqrt x) ∂μη = _
    rw [integral_const_mul]
  have hevalD : (∫ x : ℝ, dD x ∂μη) =
      (constC7' N L1 L2 Lg * Real.sqrt D) * (∫ x : ℝ, (1 - x) * Real.sqrt x ∂μη) +
        ((constC5' N L2 Lg / L1) * (δ * Real.sqrt D * Real.expIntegralE1 (δ / L1))) *
          (∫ x : ℝ, 1 / Real.sqrt x ∂μη) := by
    change ∫ x : ℝ, ((constC7' N L1 L2 Lg * Real.sqrt D) * ((1 - x) * Real.sqrt x) +
      ((constC5' N L2 Lg / L1) * (δ * Real.sqrt D * Real.expIntegralE1 (δ / L1))) *
        (1 / Real.sqrt x)) ∂μη = _
    rw [integral_add (hint_1sub_mul.const_mul _) (hint_inv.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [superRegionIIBound_def]
  dsimp only [D] at hevalA hevalB hevalC hevalD
  linarith

/-- Under the paper's normalization $1 \le L_1$ (e.g. $L_1 = 1$), $C_5' / L_1 \le C_5'$, so
`expected_snrLossPos_superRegionII_le` also implies the unscaled $C_5'$ bound printed in
Eq. `\eqref{eq:DXII}`. -/
theorem expected_snrLossPos_superRegionII_le_of_one_le_L1 {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 1 ≤ L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {H1 H2 η : Ω → ℝ} {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    (hint_1sub_div : Integrable (fun x : ℝ ↦ (1 - x) / Real.sqrt x) μη)
    (hint_1sub_mul : Integrable (fun x : ℝ ↦ (1 - x) * Real.sqrt x) μη)
    (hint_inv : Integrable (fun x : ℝ ↦ 1 / Real.sqrt x) μη)
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) Pmeas) :
    (∫ ω : Ω, regionalSnrLossPos (SuperRegionII B δ) P eps B δ
        (H1 ω) (H2 ω) (η ω * H2 ω) ∂Pmeas)
      ≤ let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
        (constC6' N L1 L2 Lg + constC7' N L1 L2 Lg) * Real.sqrt D *
            (∫ x : ℝ, ((1 - x) / Real.sqrt x) ∂μη) +
          constC7' N L1 L2 Lg * Real.sqrt D *
            (∫ x : ℝ, ((1 - x) * Real.sqrt x) ∂μη) +
          ((constC9' N L1 L2 Lg + constC10' N L1 L2 Lg +
            constC5' N L2 Lg * Real.expIntegralE1 (δ / L1)) * (δ * Real.sqrt D) +
            constC5' N L2 Lg * Real.sqrt (2 * δ)) *
            (∫ x : ℝ, (1 / Real.sqrt x) ∂μη) := by
  have hL1_pos : 0 < L1 := zero_lt_one.trans_le hL1
  refine (expected_snrLossPos_superRegionII_le hN hNeven hL1_pos hL2 hLg hP heps hδ hB
    hη_supp hint_1sub_div hint_1sub_mul hint_inv hlaw).trans ?_
  rw [superRegionIIBound_def]
  dsimp only
  have hdiv : constC5' N L2 Lg / L1 ≤ constC5' N L2 Lg :=
    div_le_self (constC5'_pos (by omega) hL2 hLg).le hL1
  have hE1 : 0 ≤ Real.expIntegralE1 (δ / L1) := (Real.expIntegralE1_pos (div_pos hδ hL1_pos)).le
  have hinv_nn : 0 ≤ ∫ x : ℝ, 1 / Real.sqrt x ∂μη := integral_nonneg fun x ↦ by positivity
  have hfac : 0 ≤ Real.expIntegralE1 (δ / L1) * (δ * Real.sqrt ((((2 : ℝ) ^ B) - 1) * δ)) *
      (∫ x : ℝ, 1 / Real.sqrt x ∂μη) := by positivity
  nlinarith

/-- Specialization of Lemma 1 (`\label{lemma_1}`, Eq. `\eqref{eq:DXII}`) to the Beta approximation
$\eta \sim \mathrm{Beta}(r_1, r_2)$ with moment-matching parameters
$r_1 = \mathrm{betaShapeR1}(\mu, v)$, $r_2 = \mathrm{betaShapeR2}(\mu, v)$. -/
theorem expected_snrLossPos_superRegionII_beta_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ μ v : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hv : 0 < v) (hv_lt : v < 2 * μ ^ 2 * (1 - μ))
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {H1 H2 η : Ω → ℝ}
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod
        (betaMeasure (betaShapeR1 μ v) (betaShapeR2 μ v)))) Pmeas) :
    let r1 : ℝ := betaShapeR1 μ v
    let r2 : ℝ := betaShapeR2 μ v
    (∫ ω : Ω, regionalSnrLossPos (SuperRegionII B δ) P eps B δ
        (H1 ω) (H2 ω) (η ω * H2 ω) ∂Pmeas)
      ≤ superRegionIIBound N L1 L2 Lg δ B
          (ProbabilityTheory.beta (r1 - 1 / 2) (r2 + 1) / ProbabilityTheory.beta r1 r2)
          (ProbabilityTheory.beta (r1 + 1 / 2) (r2 + 1) / ProbabilityTheory.beta r1 r2)
          (ProbabilityTheory.beta (r1 - 1 / 2) r2 / ProbabilityTheory.beta r1 r2) := by
  intro r1 r2
  have hr1 : 1 / 2 < r1 := betaShapeR1_gt_half_of_lt hv hv_lt
  have hr1_pos : 0 < r1 := by linarith
  have hr2 : 0 < r2 := betaShapeR2_pos hμ0 hμ1 hv
  have : IsProbabilityMeasure (betaMeasure r1 r2) :=
    ProbabilityTheory.isProbabilityMeasureBeta hr1_pos hr2
  have hsupp : ∀ᵐ x ∂(betaMeasure r1 r2), 0 < x ∧ x ≤ 1 := by
    filter_upwards [ae_mem_Ioo_betaMeasure r1 r2] with x hx
    exact ⟨hx.1, hx.2.le⟩
  refine (expected_snrLossPos_superRegionII_le hN hNeven hL1 hL2 hLg hP heps hδ hB hsupp
    (integrable_one_sub_div_sqrt_betaMeasure hr1 hr2)
    (integrable_one_sub_mul_sqrt_betaMeasure hr1_pos hr2)
    (integrable_inv_sqrt_betaMeasure hr1 hr2) hlaw).trans_eq ?_
  rw [integral_one_sub_div_sqrt_betaMeasure hr1 hr2,
    integral_one_sub_mul_sqrt_betaMeasure hr1_pos hr2,
    integral_inv_sqrt_betaMeasure hr1 hr2]

/-! ### Lemma 2: Upper Bound on $\mathbb{E}[\Delta X_{\mathrm{III}}^+]$ -/

/-- Closed-form upper bound for $\mathbb{E}[\Delta X_{\mathrm{III}}^+]$ in Lemma 2
(`\label{lemma_2}`, Eq. `\eqref{eq:DXIII}`). -/
@[expose] def superRegionIIIBound (N : ℕ) (L1 L2 Lg δ : ℝ) (B : ℕ) : ℝ :=
  let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
  2 * constC11 N L2 Lg * (1 + D / L1) * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
      ∑ k ∈ Finset.range ((3 * N + 4) / 2),
        (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) +
    constC12Repaired N L1 L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
      ∑ k ∈ Finset.range (3 * N / 2),
        (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ)

/-- Unfolding lemma for `superRegionIIIBound`. -/
theorem superRegionIIIBound_def (N : ℕ) (L1 L2 Lg δ : ℝ) (B : ℕ) :
    superRegionIIIBound N L1 L2 Lg δ B =
      let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
      2 * constC11 N L2 Lg * (1 + D / L1) * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) +
        constC12Repaired N L1 L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range (3 * N / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := rfl

/-- Nonnegativity of `superRegionIIIBound`. -/
theorem superRegionIIIBound_nonneg {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg δ : ℝ}
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) :
    0 ≤ superRegionIIIBound N L1 L2 Lg δ B := by
  have := constC11_pos hN hL2 hLg
  have := constC12Repaired_pos hN hL1 L2 Lg
  have hD : 0 ≤ (((2 : ℝ) ^ B) - 1) * δ :=
    (le_two_pow_sub_one_mul_delta hB hδ).trans' hδ.le
  unfold superRegionIIIBound
  dsimp only
  refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))

/-- **Lemma 2** (`\label{lemma_2}`, Eq. `\eqref{eq:DXIII}`, Appendix C): upper bound on the
expected positive-part normalized SNR loss $\mathbb{E}[\Delta X_{\mathrm{III}}^+]$ in Super
Region III for any RVQ gain-ratio law $\mu_\eta$ supported on $(0, 1]$. -/
theorem expected_snrLossPos_superRegionIII_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {H1 H2 η : Ω → ℝ} {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) Pmeas) :
    (∫ ω : Ω, regionalSnrLossPos (SuperRegionIII B δ) P eps B δ
        (H1 ω) (H2 ω) (η ω * H2 ω) ∂Pmeas)
      ≤ superRegionIIIBound N L1 L2 Lg δ B := by
  let μtriple := (expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)
  let μ12 := (expMeasure (1 / L1)).prod (risGainMeasure N L2 Lg)
  set D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
  let fIII : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (SuperRegionIII B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  have hmeas_III : Measurable fIII :=
    measurable_regionalSnrLossPos P eps B δ (measurableSet_superRegionIII B δ)
  change ∫ ω : Ω, (fIII ∘ fun ω ↦ (H1 ω, H2 ω, η ω)) ω ∂Pmeas ≤ _
  rw [hlaw.integral_comp hmeas_III.aestronglyMeasurable]
  dsimp only [fIII]
  have hae_decomp : (fun p : ℝ × ℝ × ℝ ↦
      regionalSnrLossPos (SuperRegionIII B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1))
      =ᶠ[ae μtriple]
      fun p : ℝ × ℝ × ℝ ↦
        regionalSnrLossPos (RegionIIIA B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) +
        regionalSnrLossPos (RegionIIIB B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) +
        regionalSnrLossPos (RegionIIIC B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1) :=
    Filter.Eventually.of_forall fun _ ↦
      regionalSnrLossPos_superRegionIII_eq P eps hδ hB
  let fA : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIIIA B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  let fB : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIIIB B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  let fC : ℝ × ℝ × ℝ → ℝ := fun p ↦
    regionalSnrLossPos (RegionIIIC B δ) P eps B δ p.1 p.2.1 (p.2.2 * p.2.1)
  have hIntA : Integrable fA μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIIA B δ)
  have hIntB : Integrable fB μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIIB B δ)
  have hIntC : Integrable fC μtriple :=
    integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIIC B δ)
  rw [integral_congr_ae hae_decomp]
  have hIntAB : Integrable (fun p : ℝ × ℝ × ℝ ↦ fA p + fB p) μtriple := hIntA.add hIntB
  change ∫ p : ℝ × ℝ × ℝ, (fA p + fB p + fC p) ∂μtriple ≤ _
  rw [integral_add hIntAB hIntC, integral_add hIntA hIntB]
  dsimp only [fA, fB, fC, μtriple]
  rw [integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIIA B δ),
    integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIIB B δ),
    integral_regional_triple_eq_eta hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_regionIIIC B δ)]
  let mA : ℝ := constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
      ∑ k ∈ Finset.range ((3 * N + 4) / 2),
        (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) +
    constC12Repaired N L1 L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
      ∑ k ∈ Finset.range (3 * N / 2),
        (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ)
  let mB : ℝ := constC11 N L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
    ∑ k ∈ Finset.range ((3 * N + 4) / 2),
      (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ)
  let mC : ℝ := 2 * (constC11 N L2 Lg / L1) * D * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
    ∑ k ∈ Finset.range ((3 * N + 4) / 2),
      (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ)
  have hleA : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIIIA B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤ mA := by
    refine (integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIIIA B δ) (integrable_const mA) fun x hx0 hx1 ↦
        regionIIIA_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1)
      (integrable_const mA) ?_).trans_eq ?_
    · filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
      exact regionIIIA_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1
    · simp [integral_const, probReal_univ]
  have hleB : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIIIB B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤ mB := by
    refine (integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIIIB B δ) (integrable_const mB) fun x hx0 hx1 ↦
        regionIIIB_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1)
      (integrable_const mB) ?_).trans_eq ?_
    · filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
      exact regionIIIB_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1
    · simp [integral_const, probReal_univ]
  have hleC : (∫ x : ℝ, (∫ p12 : ℝ × ℝ,
      regionalSnrLossPos (RegionIIIC B δ) P eps B δ p12.1 p12.2 (x * p12.2) ∂μ12) ∂μη) ≤ mC := by
    refine (integral_mono_ae
      (integrable_cond_regional_eta hN hNeven hL1 hL2 hLg P eps δ B hη_supp
        (measurableSet_regionIIIC B δ) (integrable_const mC) fun x hx0 hx1 ↦
        regionIIIC_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1)
      (integrable_const mC) ?_).trans_eq ?_
    · filter_upwards [hη_supp] with x ⟨hx0, hx1⟩
      exact regionIIIC_cond_expected_le hN hNeven hL1 hL2 hLg hP heps hδ hB hx0 hx1
    · simp [integral_const, probReal_univ]
  rw [superRegionIIIBound_def]
  have hsum : mA + mB + mC =
      2 * constC11 N L2 Lg * (1 + D / L1) * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range ((3 * N + 4) / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) +
        constC12Repaired N L1 L2 Lg * Real.exp (-2 * Real.sqrt D / risScaleC2 L2 Lg) *
          ∑ k ∈ Finset.range (3 * N / 2),
            (2 * Real.sqrt (D / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
    dsimp only [mA, mB, mC]; ring
  dsimp only [D] at hsum
  linarith

/-! ### Theorem 1: Expected SNR Loss and Average Strong-User Rate-Loss Upper Bound -/

/-- **Theorem 1, Part I** (`\label{theorem_1}`, Eq. `\eqref{eq:DX}`): upper bound on the expected
positive-part normalized SNR loss $\mathbb{E}[\Delta X^+]$ combining Super Regions I, II, and
III. -/
theorem expected_snrLossPos_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω}
    {H1 H2 η : Ω → ℝ} {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    (hint_1sub_div : Integrable (fun x : ℝ ↦ (1 - x) / Real.sqrt x) μη)
    (hint_1sub_mul : Integrable (fun x : ℝ ↦ (1 - x) * Real.sqrt x) μη)
    (hint_inv : Integrable (fun x : ℝ ↦ 1 / Real.sqrt x) μη)
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) Pmeas) :
    (∫ ω : Ω, snrLossPos P eps (H1 ω) (H2 ω) (η ω * H2 ω)
        (uniformQuantizer B δ (H1 ω)) (uniformQuantizer B δ (η ω * H2 ω)) ∂Pmeas)
      ≤ superRegionIIBound N L1 L2 Lg δ B
          (∫ x : ℝ, ((1 - x) / Real.sqrt x) ∂μη)
          (∫ x : ℝ, ((1 - x) * Real.sqrt x) ∂μη)
          (∫ x : ℝ, (1 / Real.sqrt x) ∂μη) +
        superRegionIIIBound N L1 L2 Lg δ B := by
  have hII := expected_snrLossPos_superRegionII_le hN hNeven hL1 hL2 hLg hP heps hδ hB
    hη_supp hint_1sub_div hint_1sub_mul hint_inv hlaw
  have hIII := expected_snrLossPos_superRegionIII_le hN hNeven hL1 hL2 hLg hP heps hδ hB
    hη_supp hlaw
  have hIntII : Integrable (fun ω : Ω ↦
      regionalSnrLossPos (SuperRegionII B δ) P eps B δ (H1 ω) (H2 ω) (η ω * H2 ω)) Pmeas :=
    hlaw.integrable_comp (integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_superRegionII B δ))
  have hIntIII : Integrable (fun ω : Ω ↦
      regionalSnrLossPos (SuperRegionIII B δ) P eps B δ (H1 ω) (H2 ω) (η ω * H2 ω)) Pmeas :=
    hlaw.integrable_comp (integrable_regional_triple hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp
      (measurableSet_superRegionIII B δ))
  have hae_p : ∀ᵐ ω ∂Pmeas, 0 < H1 ω ∧ 0 < H2 ω ∧ 0 < η ω ∧ η ω ≤ 1 :=
    (hlaw.ae_iff (by fun_prop)).2 (ae_pos_triple hN hNeven L1 hL2 hLg hη_supp)
  have hae_sum : (fun ω : Ω ↦ snrLossPos P eps (H1 ω) (H2 ω) (η ω * H2 ω)
      (uniformQuantizer B δ (H1 ω)) (uniformQuantizer B δ (η ω * H2 ω)))
      =ᶠ[ae Pmeas]
      fun ω : Ω ↦
        regionalSnrLossPos (SuperRegionII B δ) P eps B δ (H1 ω) (H2 ω) (η ω * H2 ω) +
        regionalSnrLossPos (SuperRegionIII B δ) P eps B δ (H1 ω) (H2 ω) (η ω * H2 ω) := by
    filter_upwards [hae_p] with ω ⟨hp1, hp2, _, hpη1⟩
    exact snrLossPos_eq_superRegionII_add_superRegionIII P eps hp1.le (by positivity)
      (mul_le_of_le_one_left hp2.le hpη1) hδ hB
  rw [integral_congr_ae hae_sum, integral_add hIntII hIntIII]
  linarith

/-- Jensen's inequality step (Eq. `\eqref{eq_delta_x}`, lines 237–240):
$\mathbb{E}[\Delta R] \le \log_2(1 + P \, \mathbb{E}[\Delta X^+])$. -/
theorem expected_rateLoss_le_logb_one_add_mul_expected_snrLossPos
    {P eps : ℝ} (hP : 0 < P) (heps : 0 ≤ eps)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {H1 H2 H2Q qH1 qH2Q : Ω → ℝ}
    (hH2Q : ∀ᵐ ω ∂Pmeas, 0 ≤ H2Q ω)
    (hint_rate : Integrable
      (fun ω ↦ rateLoss P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω)) Pmeas)
    (hint_snr : Integrable
      (fun ω ↦ snrLossPos P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω)) Pmeas) :
    (∫ ω : Ω, rateLoss P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω) ∂Pmeas) ≤
      Real.logb 2 (1 + P * ∫ ω : Ω,
        snrLossPos P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω) ∂Pmeas) := by
  let X : Ω → ℝ := fun ω ↦ snrLossPos P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω)
  let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + P * x)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g := by
    refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
    dsimp only [g, Real.logb]
    simp only [smul_eq_mul, ← mul_div_assoc]
    rw [← add_div, div_le_div_iff_of_pos_right hlog2]
    have heq : 1 + P * (a * x + b * y) = a * (1 + P * x) + b * (1 + P * y) := by
      calc 1 + P * (a * x + b * y) = (a + b) + P * (a * x + b * y) := by rw [hab]
        _ = a * (1 + P * x) + b * (1 + P * y) := by ring
    rw [heq]
    exact (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
      (by change 0 < 1 + P * x; positivity) (by change 0 < 1 + P * y; positivity) ha hb hab
  have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) :=
    ContinuousOn.div_const
      (ContinuousOn.log (by fun_prop) fun x (hx : 0 ≤ x) ↦ by positivity) _
  have hX_mem : ∀ᵐ ω ∂Pmeas, X ω ∈ Set.Ici (0 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      change 0 ≤ snrLossPos P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω)
      rw [snrLossPos_def]; exact le_max_right _ _
  have hg_max_cont : Continuous fun x : ℝ ↦ g (max x 0) :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hlog_eq : (fun ω ↦ g (X ω)) = fun ω ↦ g (max (X ω) 0) := by
    funext ω
    have hX_nn : 0 ≤ X ω := by
      change 0 ≤ snrLossPos P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω)
      rw [snrLossPos_def]; exact le_max_right _ _
    rw [max_eq_left hX_nn]
  have hlog_int : Integrable (fun ω ↦ g (X ω)) Pmeas := by
    rw [hlog_eq]
    refine (hint_snr.const_mul (P / Real.log 2)).mono'
      (hg_max_cont.measurable.comp_aemeasurable hint_snr.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hX_mem] with ω (hX : 0 ≤ X ω)
    rw [max_eq_left hX]
    have h1 : 0 < 1 + P * X ω := by positivity
    have hPX : 0 ≤ P * X ω := mul_nonneg hP.le hX
    rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) (by linarith))]
    dsimp only [g, Real.logb]
    rw [div_eq_mul_inv, mul_comm,
      show P / Real.log 2 * X ω = (Real.log 2)⁻¹ * (P * X ω) by ring]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos h1).trans_eq (by ring)) (by positivity)
  have hpt : (fun ω ↦ rateLoss P eps (H1 ω) (H2 ω) (H2Q ω) (qH1 ω) (qH2Q ω)) ≤ᶠ[ae Pmeas]
      fun ω ↦ g (X ω) := by
    filter_upwards [hH2Q] with ω hH2Qω
    exact rateLoss_le_logb_one_add_mul_snrLossPos hP heps hH2Qω
  exact (integral_mono_ae hint_rate hlog_int hpt).trans
    (hg_conc.le_map_integral hg_cont isClosed_Ici hX_mem hint_snr hlog_int)

private lemma abs_rateLoss_le_mul_add {P eps H1 H2 H2Q q1 q2 : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH1 : 0 < H1) (hH2 : 0 < H2)
    (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2) (hq1_le : q1 ≤ H1) (hq2_le : q2 ≤ H2)
    (hX_le : snrLossPos P eps H1 H2 H2Q q1 q2 ≤ 2 * (H1 + H2)) :
    |rateLoss P eps H1 H2 H2Q q1 q2| ≤ (P / Real.log 2) * ((2 + P) * (H1 + H2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : ∀ u : ℝ, 0 ≤ u → u ≤ (2 + P) * (H1 + H2) →
      Real.logb 2 (1 + P * u) ≤ (P / Real.log 2) * ((2 + P) * (H1 + H2)) := by
    intro u hu hu_le
    rw [Real.logb, div_le_iff₀ hlog2,
      show P / Real.log 2 * ((2 + P) * (H1 + H2)) * Real.log 2 =
        P * ((2 + P) * (H1 + H2)) by field_simp]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + P * u)
    have h2 : P * u ≤ P * ((2 + P) * (H1 + H2)) := mul_le_mul_of_nonneg_left hu_le hP.le
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [rateLoss_def]
    split_ifs with hfeas
    · rw [nomaFeasible_def] at hfeas
      obtain ⟨hmin_q, _, hmin_q_eps⟩ := hfeas
      have hq1_pos : 0 < q1 := (lt_min_iff.1 hmin_q).1
      have hq2_pos : 0 < q2 := (lt_min_iff.1 hmin_q).2
      have heps_q1 : eps ≤ P * q1 :=
        hmin_q_eps.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hP.le)
      have heps_q2 : eps ≤ P * q2 :=
        hmin_q_eps.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le)
      have hβH1 := nomaPowerFactor_mem_Icc hP heps hH1
        (heps_q1.trans (mul_le_mul_of_nonneg_left hq1_le hP.le))
      have hβH2 := nomaPowerFactor_mem_Icc hP heps hH2
        (heps_q2.trans (mul_le_mul_of_nonneg_left hq2_le hP.le))
      have hβq1 := nomaPowerFactor_mem_Icc hP heps hq1_pos heps_q1
      have hβq2 := nomaPowerFactor_mem_Icc hP heps hq2_pos heps_q2
      have hX_nn : 0 ≤ strongUserSNR P eps H1 H2 := by
        rw [strongUserSNR_def]; split_ifs
        · exact mul_nonneg hβH2.1 hH1.le
        · exact mul_nonneg hβH1.1 hH2.le
      set Xq := rawQuantizedStrongUserSNR P eps H1 H2 H2Q q1 q2
      have hXq_nn : 0 ≤ Xq := by
        dsimp only [Xq]; rw [rawQuantizedStrongUserSNR_def]; split_ifs
        · exact mul_nonneg hβq2.1 hH1.le
        · exact div_nonneg (by nlinarith) (by nlinarith)
        · exact mul_nonneg hβq1.1 hH2Q
        · exact div_nonneg (by nlinarith) (by nlinarith)
      have hXq_le : Xq ≤ (2 + P) * (H1 + H2) := by
        dsimp only [Xq]; rw [rawQuantizedStrongUserSNR_def]; split_ifs
        · nlinarith
        · have hden : 1 ≤ nomaPowerFactor P eps q2 * P * q2 + 1 := by nlinarith
          have hnum : (1 - nomaPowerFactor P eps q2) * P * q2 ≤ P * H2 := by nlinarith
          exact (div_le_self (by nlinarith) hden).trans (by nlinarith)
        · nlinarith
        · have hden : 1 ≤ nomaPowerFactor P eps q1 * P * q1 + 1 := by nlinarith
          have hnum : (1 - nomaPowerFactor P eps q1) * P * q1 ≤ P * H1 := by nlinarith
          exact (div_le_self (by nlinarith) hden).trans (by nlinarith)
      have hlogX_nn : 0 ≤ Real.logb 2 (1 + P * strongUserSNR P eps H1 H2) :=
        Real.logb_nonneg (by norm_num) (by nlinarith)
      have hlogXq_le := hlog_eq Xq hXq_nn hXq_le
      linarith
    · simp only [Left.neg_nonpos_iff]; positivity
  · have hX_nn : 0 ≤ snrLossPos P eps H1 H2 H2Q q1 q2 := by
      rw [snrLossPos_def]; exact le_max_right _ _
    have hX_le' : snrLossPos P eps H1 H2 H2Q q1 q2 ≤ (2 + P) * (H1 + H2) :=
      hX_le.trans (by nlinarith)
    exact (rateLoss_le_logb_one_add_mul_snrLossPos hP heps hH2Q).trans
      (hlog_eq _ hX_nn hX_le')

/-- **Theorem 1, Part II** (`\label{theorem_1}`, Eq. `\eqref{eq:rate_loss_upper_bound}`):
closed-form upper bound on the expected strong-user rate loss $\mathbb{E}[\Delta R]$ in
limited-feedback RIS-aided NOMA. -/
theorem expected_rateLoss_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L1 L2 Lg P eps δ : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    (hP : 0 < P) (heps : 0 ≤ eps) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B)
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {H1 H2 η : Ω → ℝ} {μη : Measure ℝ} [IsProbabilityMeasure μη]
    (hη_supp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1)
    (hint_1sub_div : Integrable (fun x : ℝ ↦ (1 - x) / Real.sqrt x) μη)
    (hint_1sub_mul : Integrable (fun x : ℝ ↦ (1 - x) * Real.sqrt x) μη)
    (hint_inv : Integrable (fun x : ℝ ↦ 1 / Real.sqrt x) μη)
    (hlaw : HasLaw (fun ω ↦ (H1 ω, H2 ω, η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) Pmeas) :
    (∫ ω : Ω, rateLoss P eps (H1 ω) (H2 ω) (η ω * H2 ω)
        (uniformQuantizer B δ (H1 ω)) (uniformQuantizer B δ (η ω * H2 ω)) ∂Pmeas)
      ≤ Real.logb 2 (1 + P * (superRegionIIBound N L1 L2 Lg δ B
          (∫ x : ℝ, ((1 - x) / Real.sqrt x) ∂μη)
          (∫ x : ℝ, ((1 - x) * Real.sqrt x) ∂μη)
          (∫ x : ℝ, (1 / Real.sqrt x) ∂μη) +
        superRegionIIIBound N L1 L2 Lg δ B)) := by
  have hint_snr := integrable_snrLossPos hN hNeven hL1 hL2 hLg hP heps hδ hB hη_supp hlaw
  have hint_rate : Integrable (fun ω : Ω ↦ rateLoss P eps (H1 ω) (H2 ω) (η ω * H2 ω)
      (uniformQuantizer B δ (H1 ω)) (uniformQuantizer B δ (η ω * H2 ω))) Pmeas := by
    have hφ : Integrable (fun p : ℝ × ℝ × ℝ ↦
        rateLoss P eps p.1 p.2.1 (p.2.2 * p.2.1)
          (uniformQuantizer B δ p.1) (uniformQuantizer B δ (p.2.2 * p.2.1)))
        ((expMeasure (1 / L1)).prod ((risGainMeasure N L2 Lg).prod μη)) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ((integrable_dom_triple hN hNeven hL1 hL2 hLg μη).const_mul
          ((P / Real.log 2) * (2 + P))).mono'
        (measurable_rateLoss P eps B δ).aestronglyMeasurable ?_
      filter_upwards [ae_pos_triple hN hNeven L1 hL2 hLg hη_supp] with p ⟨hp1, hp2, _, hpη1⟩
      have hbound_le : (P / Real.log 2) * ((2 + P) * (p.1 + p.2.1)) ≤
          ((P / Real.log 2) * (2 + P)) * (2 * (p.1 + p.2.1)) := by
        have hpos : 0 ≤ (P / Real.log 2) * ((2 + P) * (p.1 + p.2.1)) := by positivity
        nlinarith
      rw [Real.norm_eq_abs]
      exact (abs_rateLoss_le_mul_add hP heps hp1 hp2 (by positivity)
        (mul_le_of_le_one_left hp2.le hpη1)
        (uniformQuantizer_le_self hp1.le hδ hB)
        ((uniformQuantizer_le_self (by positivity) hδ hB).trans
          (mul_le_of_le_one_left hp2.le hpη1))
        (snrLossPos_le_two_mul_add hP heps hδ hB hp1.le (by positivity)
          (mul_le_of_le_one_left hp2.le hpη1))).trans hbound_le
    exact hlaw.integrable_comp hφ
  have hae_p : ∀ᵐ ω ∂Pmeas, 0 < H1 ω ∧ 0 < H2 ω ∧ 0 < η ω ∧ η ω ≤ 1 :=
    (hlaw.ae_iff (by fun_prop)).2 (ae_pos_triple hN hNeven L1 hL2 hLg hη_supp)
  have hjensen := expected_rateLoss_le_logb_one_add_mul_expected_snrLossPos hP heps
    (hae_p.mono fun _ ⟨_, hp2, hpη0, _⟩ ↦ mul_nonneg hpη0.le hp2.le) hint_rate hint_snr
  have hsnr_le := expected_snrLossPos_le hN hNeven hL1 hL2 hLg hP heps hδ hB
    hη_supp hint_1sub_div hint_1sub_mul hint_inv hlaw
  have hsnr_nn : 0 ≤ ∫ ω : Ω, snrLossPos P eps (H1 ω) (H2 ω) (η ω * H2 ω)
      (uniformQuantizer B δ (H1 ω)) (uniformQuantizer B δ (η ω * H2 ω)) ∂Pmeas :=
    integral_nonneg fun ω ↦ by rw [snrLossPos_def]; exact le_max_right _ _
  exact hjensen.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith))

end Papers.arxiv_2301_13243
