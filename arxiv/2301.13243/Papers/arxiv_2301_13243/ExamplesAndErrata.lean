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

public import Papers.arxiv_2301_13243.ChannelDistributions
public import Papers.arxiv_2301_13243.RateLossTheorem

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2301_13243.RegionDoubleIntegrals

/-!
# Intended-Domain Non-Vacuity Witness and Source Discrepancy Counterexamples

This module provides:

1. `intendedDomain_joint_nonvacuity`: an explicit, non-degenerate instantiation of the full
   complex-Gaussian RIS-aided NOMA channel model (`ChannelParams` with $N = 10$ RIS reflecting
   elements, $B = 4$ quantization bits, $P = 100$, $\epsilon = 1$, and Beta-distributed RVQ gain
   ratio $\eta \sim \mathrm{Beta}(r_1, r_2)$ matched to $\mu = 0.7, v = 0.02$) verifying that all
   hypotheses of `hasLaw_directGain`, `hasLaw_risMaxGain`, `hasLaw_channelTriple_of_indep`,
   `expected_snrLossPos_superRegionII_beta_le`, and `expected_rateLoss_le` hold jointly on a
   genuine product probability space.
2. Compiling counterexamples and distributional disproofs on the canonical domain carriers for the
   three mathematical errata identified in `main.tex`
   (`arXiv:2301.13243v1`):
   - `erratum1_negative_raw_snrLoss_counterexample` and
     `erratum1_strictly_feasible_negative_raw_snrLoss_counterexample`: negative raw $\Delta X$ and
     non-positive $1 + P \Delta X$ under inaccurate quantized user ordering
     (`eq_rateloss`–`eq_delta_x`), including under strict full-CSI Problem (3) feasibility.
   - `erratum2_missing_inv_L1_counterexample` and `erratum2_regionIID_printed_bound_false`: strict
     necessity of the $1 / L_1$ factor in Region II.D (`eq:DXII` and `eq_XIID_new`), together with
     a genuine distributional disproof of the printed Region II.D bound on the actual channel-gain
     product law.
   - `erratum3_constC12_and_tail_poly_counterexample` and `erratum3_lemma2_printed_bound_false`:
     discrepancy between `constC12Repaired` and `constC12Paper`, strict underestimation of the full
     Erlang polynomial $\sum_{k=0}^m u^k / k!$ by $1 + u^m$, and a genuine distributional disproof
     of Lemma 2 (`eq:DXIII`) as printed on the actual channel-gain product law.

## Main declarations

* `Papers.arxiv_2301_13243.intendedDomain_joint_nonvacuity`
* `Papers.arxiv_2301_13243.erratum1_negative_raw_snrLoss_counterexample`
* `Papers.arxiv_2301_13243.erratum1_strictly_feasible_negative_raw_snrLoss_counterexample`
* `Papers.arxiv_2301_13243.erratum2_missing_inv_L1_counterexample`
* `Papers.arxiv_2301_13243.erratum2_regionIID_printed_bound_false`
* `Papers.arxiv_2301_13243.erratum3_constC12_and_tail_poly_counterexample`
* `Papers.arxiv_2301_13243.erratum3_lemma2_printed_bound_false`

## Source correspondence

* `main.tex`:
  - Section V (lines 315–356): `intendedDomain_joint_nonvacuity` ($N = 10$, $B = 4$).
  - Section IV, Eqs. `\eqref{eq_rateloss}`–`\eqref{eq_delta_x}` (lines 231–240):
    `erratum1_negative_raw_snrLoss_counterexample`,
    `erratum1_strictly_feasible_negative_raw_snrLoss_counterexample`.
  - Section IV.B, Eq. `\eqref{eq:DXII}` (line 271) and Appendix A, Eq. `\eqref{eq_XIID_new}`
    (line 384): `erratum2_missing_inv_L1_counterexample`,
    `erratum2_regionIID_printed_bound_false`.
  - Section IV.C, Eq. `\eqref{eq:DXIII}` (lines 282–288) and Appendix C, Eqs.
    `\eqref{DXIIIA_new}`, `\eqref{DXIIIB_new}`, `\eqref{eq_DXIIICeta_new}` (lines 448–463):
    `erratum3_constC12_and_tail_poly_counterexample`, `erratum3_lemma2_printed_bound_false`.

## Formalization Notes

* `main.tex` (`arXiv:2301.13243v1`):
  1. Eqs. `\eqref{eq_rateloss}`–`\eqref{eq_delta_x}` (lines 231–240): raw $\Delta X$ can be
     negative and $1 + P \Delta X \le 0$ under inaccurate user ordering; Theorem 1 requires
     $\Delta X^+ = \max(\Delta X, 0)$.
  2. Eq. `\eqref{eq:DXII}` (line 271) and Appendix A, Eq. `\eqref{eq_XIID_new}` (line 384):
     missing $1 / L_1$ factor in $(\delta / L_1) \mathrm{E}_1(\delta / L_1)$.
  3. Eqs. `\eqref{eq:DXIII}`, `\eqref{DXIIIA_new}`, `\eqref{DXIIIB_new}`, and
     `\eqref{eq_DXIIICeta_new}` (lines 282–288, 448–463): upper-tail constant is
     `constC12Repaired` rather than `constC12Paper`, and each upper-tail incomplete gamma bound
     retains the full Erlang polynomial $\sum_{k=0}^m u^k / k!$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13243

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Real

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ1 : Measure α) (μ2 : Measure β) [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ1.prod μ2) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hpre : (Prod.fst : α × β → α) ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by
    ext ⟨a, b⟩; simp
  have hfst : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  have hsnd : (Prod.snd : α × β → β) ⁻¹' t = Set.univ ×ˢ t := by ext ⟨a, b⟩; simp
  rw [hpre, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {μ' : Measure Ω'} {f : Ω' → α} {g : Ω' → β} {φ : Ω → Ω'}
    (h : IndepFun f g μ') (hφ : MeasurePreserving φ μ μ')
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 : (f ∘ φ) ⁻¹' s ∩ (g ∘ φ) ⁻¹' t = φ ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  have h2 : (f ∘ φ) ⁻¹' s = φ ⁻¹' (f ⁻¹' s) := rfl
  have h3 : (g ∘ φ) ⁻¹' t = φ ⁻¹' (g ⁻¹' t) := rfl
  rw [h1, h2, h3,
    hφ.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hφ.measure_preimage (hf hs).nullMeasurableSet,
    hφ.measure_preimage (hg ht).nullMeasurableSet]
  exact h s t hs ht

private lemma measurable_risMaxGain_prod {N : ℕ} :
    Measurable (fun q : (Fin N → ℂ) × (Fin N → ℂ) ↦ risMaxGain q.1 q.2) := by
  simp only [risMaxGain_def, doubleRayleighSum_def]
  fun_prop

/-- **Intended-Domain Joint Non-Vacuity Witness**: on the genuine complex-Gaussian and Beta
product probability space for an $N = 10$ RIS-aided NOMA downlink ($B = 4$ quantization bits,
$L_1 = 10^{-6}$, $L_2 = 10^{-7}$, $L_g = 10^{-5}$, $P = 10^7$, $\epsilon = 1$, $\delta = 10^{-6}$,
so $\epsilon \le P \delta$ and quantized NOMA is feasible across all of Super Regions II and III,
and Beta-distributed RVQ gain ratio $\eta \sim \mathrm{Beta}(r_1, r_2)$ matched to
$\mu = 0.7$, $v = 0.02$), all distributional, integrability, and parameter hypotheses of Theorem 1
(`expected_rateLoss_le`) hold jointly and yield the concrete expected rate-loss upper bound. -/
theorem intendedDomain_joint_nonvacuity :
    ∃ (params : ChannelParams) (P eps δ μ v : ℝ) (B : ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (Pmeas : Measure Ω) (_ : IsProbabilityMeasure Pmeas)
      (h1 : Ω → ℂ) (h2 g : Ω → Fin params.N → ℂ) (η : Ω → ℝ),
      params.N = 10 ∧ B = 4 ∧ 0 < P ∧ 0 ≤ eps ∧ 0 < δ ∧ eps ≤ P * δ ∧ 1 ≤ B ∧
      0 < μ ∧ μ < 1 ∧ 0 < v ∧ v < 2 * μ ^ 2 * (1 - μ) ∧
      let r1 : ℝ := betaShapeR1 μ v
      let r2 : ℝ := betaShapeR2 μ v
      HasLaw (fun ω ↦ (‖h1 ω‖ ^ 2, risMaxGain (h2 ω) (g ω), η ω))
        ((expMeasure (1 / params.L1)).prod
          ((risGainMeasure params.N params.L2 params.Lg).prod (betaMeasure r1 r2))) Pmeas ∧
      (∫ ω : Ω, rateLoss P eps (‖h1 ω‖ ^ 2) (risMaxGain (h2 ω) (g ω))
          (η ω * risMaxGain (h2 ω) (g ω))
          (uniformQuantizer B δ (‖h1 ω‖ ^ 2))
          (uniformQuantizer B δ (η ω * risMaxGain (h2 ω) (g ω))) ∂Pmeas) ≤
        Real.logb 2 (1 + P * (superRegionIIBound params.N params.L1 params.L2 params.Lg δ B
            (ProbabilityTheory.beta (r1 - 1 / 2) (r2 + 1) / ProbabilityTheory.beta r1 r2)
            (ProbabilityTheory.beta (r1 + 1 / 2) (r2 + 1) / ProbabilityTheory.beta r1 r2)
            (ProbabilityTheory.beta (r1 - 1 / 2) r2 / ProbabilityTheory.beta r1 r2) +
          superRegionIIIBound params.N params.L1 params.L2 params.Lg δ B)) := by
  let L1 : ℝ := 1 / 1000000
  let L2 : ℝ := 1 / 10000000
  let Lg : ℝ := 1 / 100000
  let P : ℝ := 10000000
  let eps : ℝ := 1
  let δ : ℝ := 1 / 1000000
  let μ : ℝ := 7 / 10
  let v : ℝ := 1 / 50
  have hL1 : 0 < L1 := by dsimp [L1]; norm_num
  have hL2 : 0 < L2 := by dsimp [L2]; norm_num
  have hLg : 0 < Lg := by dsimp [Lg]; norm_num
  have hP : 0 < P := by dsimp [P]; norm_num
  have heps : 0 ≤ eps := by dsimp [eps]; norm_num
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have heps_Pδ : eps ≤ P * δ := by dsimp [eps, P, δ]; norm_num
  have hμ0 : 0 < μ := by dsimp [μ]; norm_num
  have hμ1 : μ < 1 := by dsimp [μ]; norm_num
  have hv : 0 < v := by dsimp [v]; norm_num
  have hv_lt : v < 2 * μ ^ 2 * (1 - μ) := by dsimp [μ, v]; norm_num
  let params : ChannelParams :=
    { N := 10
      L1 := L1
      L2 := L2
      Lg := Lg
      hN := by omega
      hNeven := ⟨5, rfl⟩
      hL1 := hL1
      hL2 := hL2
      hLg := hLg }
  let r1 : ℝ := betaShapeR1 μ v
  let r2 : ℝ := betaShapeR2 μ v
  have hr1 : 1 / 2 < r1 := betaShapeR1_gt_half_of_lt hv hv_lt
  have hr1_pos : 0 < r1 := by linarith
  have hr2 : 0 < r2 := betaShapeR2_pos hμ0 hμ1 hv
  have : IsProbabilityMeasure (betaMeasure r1 r2) :=
    ProbabilityTheory.isProbabilityMeasureBeta hr1_pos hr2
  have : IsProbabilityMeasure (expMeasure (1 / L1)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let μh1 : Measure ℂ :=
    (properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.diagonal (fun _ : Unit ↦ (L1 : ℂ)))).map (fun f ↦ f ())
  let μh2 : Measure (Fin 10 → ℂ) :=
    properComplexGaussianMeasure (0 : Fin 10 → ℂ)
      (Matrix.diagonal (fun _ : Fin 10 ↦ (L2 : ℂ)))
  let μg : Measure (Fin 10 → ℂ) :=
    properComplexGaussianMeasure (0 : Fin 10 → ℂ)
      (Matrix.diagonal (fun _ : Fin 10 ↦ (Lg : ℂ)))
  let μη : Measure ℝ := betaMeasure r1 r2
  have : IsProbabilityMeasure μh1 :=
    { measure_univ := by
        rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ] }
  let μchan : Measure (ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ)) := μh1.prod (μh2.prod μg)
  let Ω := (ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ)) × ℝ
  let Pmeas : Measure Ω := μchan.prod μη
  let h1 : Ω → ℂ := fun ω ↦ ω.1.1
  let h2 : Ω → Fin 10 → ℂ := fun ω ↦ ω.1.2.1
  let g : Ω → Fin 10 → ℂ := fun ω ↦ ω.1.2.2
  let η : Ω → ℝ := Prod.snd
  have hmp_fst : MeasurePreserving (Prod.fst : Ω → ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ)) Pmeas μchan :=
    ⟨by fun_prop, by simp [Pmeas, Measure.map_fst_prod]⟩
  have hchan_law : HasLaw (Prod.fst : Ω → ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ)) μchan Pmeas :=
    ⟨by fun_prop, by simp [Pmeas, Measure.map_fst_prod]⟩
  have hh1_law : HasLaw h1 μh1 Pmeas :=
    (HasLaw.mk (by fun_prop) (by simp [μchan, Measure.map_fst_prod])).comp hchan_law
  have h2g : HasLaw (fun ω : Ω ↦ ω.1.2) (μh2.prod μg) Pmeas :=
    (HasLaw.mk (by fun_prop) (by simp [μchan, Measure.map_snd_prod])).comp hchan_law
  have hh2_law : HasLaw h2 μh2 Pmeas :=
    (HasLaw.mk (by fun_prop) (by simp [Measure.map_fst_prod])).comp h2g
  have hg_law : HasLaw g μg Pmeas :=
    (HasLaw.mk (by fun_prop) (by simp [Measure.map_snd_prod])).comp h2g
  have hη_law : HasLaw η μη Pmeas :=
    ⟨by dsimp [η, Ω]; fun_prop, by dsimp [η, Pmeas, Ω]; simp [Measure.map_snd_prod]⟩
  have hind_h2_g : IndepFun h2 g Pmeas := by
    have hmp2 : MeasurePreserving
        (Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → (Fin 10 → ℂ) × (Fin 10 → ℂ))
        μchan (μh2.prod μg) :=
      ⟨by fun_prop, by simp [μchan, Measure.map_snd_prod]⟩
    have hind2 : IndepFun (Prod.fst ∘ Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → Fin 10 → ℂ)
        (Prod.snd ∘ Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → Fin 10 → ℂ) μchan :=
      indepFun_comp_measurePreserving (f := Prod.fst) (g := Prod.snd)
        (indepFun_fst_snd_prod μh2 μg) hmp2 measurable_fst measurable_snd
    exact indepFun_comp_measurePreserving
      (f := (Prod.fst ∘ Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → Fin 10 → ℂ))
      (g := (Prod.snd ∘ Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → Fin 10 → ℂ))
      hind2 hmp_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hH1_law : HasLaw (fun ω ↦ ‖h1 ω‖ ^ 2) (expMeasure (1 / L1)) Pmeas :=
    hasLaw_directGain hL1 hh1_law
  have hH2_law : HasLaw (fun ω ↦ risMaxGain (h2 ω) (g ω)) (risGainMeasure 10 L2 Lg) Pmeas := by
    rw [risGainMeasure_def]
    exact hasLaw_risMaxGain (by omega) hL2 hLg hh2_law hg_law hind_h2_g
  have : IsProbabilityMeasure (risGainMeasure 10 L2 Lg) :=
    (hH2_law.isProbabilityMeasure_iff).1 inferInstance
  have hind12 : IndepFun (fun ω ↦ ‖h1 ω‖ ^ 2) (fun ω ↦ risMaxGain (h2 ω) (g ω)) Pmeas := by
    have hind12_chan : IndepFun
        ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘
          (Prod.fst : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → ℂ))
        ((fun q : (Fin 10 → ℂ) × (Fin 10 → ℂ) ↦ risMaxGain q.1 q.2) ∘
          (Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → (Fin 10 → ℂ) × (Fin 10 → ℂ))) μchan :=
      (indepFun_fst_snd_prod μh1 (μh2.prod μg)).comp
        (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2) measurable_risMaxGain_prod
    exact indepFun_comp_measurePreserving
      (f := (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (Prod.fst : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → ℂ))
      (g := (fun q : (Fin 10 → ℂ) × (Fin 10 → ℂ) ↦ risMaxGain q.1 q.2) ∘
        (Prod.snd : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) → (Fin 10 → ℂ) × (Fin 10 → ℂ)))
      hind12_chan hmp_fst
      ((by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).comp measurable_fst)
      (measurable_risMaxGain_prod.comp measurable_snd)
  have hind12η : IndepFun (fun ω ↦ (‖h1 ω‖ ^ 2, risMaxGain (h2 ω) (g ω))) η Pmeas :=
    (indepFun_fst_snd_prod μchan μη).comp
      ((by fun_prop : Measurable fun c : ℂ × (Fin 10 → ℂ) × (Fin 10 → ℂ) ↦ ‖c.1‖ ^ 2).prodMk
        (measurable_risMaxGain_prod.comp measurable_snd))
      measurable_id
  have htriple : HasLaw (fun ω ↦ (‖h1 ω‖ ^ 2, risMaxGain (h2 ω) (g ω), η ω))
      ((expMeasure (1 / L1)).prod ((risGainMeasure 10 L2 Lg).prod μη)) Pmeas :=
    hasLaw_channelTriple_of_indep hH1_law hH2_law hη_law hind12 hind12η
  have hsupp : ∀ᵐ x ∂μη, 0 < x ∧ x ≤ 1 := by
    filter_upwards [ae_mem_Ioo_betaMeasure r1 r2] with x hx
    exact ⟨hx.1, hx.2.le⟩
  have hrate_le := expected_rateLoss_le (by omega : 2 ≤ 10) ⟨5, rfl⟩ hL1 hL2 hLg hP heps hδ
    (by omega : 1 ≤ 4) hsupp
    (integrable_one_sub_div_sqrt_betaMeasure hr1 hr2)
    (integrable_one_sub_mul_sqrt_betaMeasure hr1_pos hr2)
    (integrable_inv_sqrt_betaMeasure hr1 hr2) htriple
  rw [integral_one_sub_div_sqrt_betaMeasure hr1 hr2,
    integral_one_sub_mul_sqrt_betaMeasure hr1_pos hr2,
    integral_inv_sqrt_betaMeasure hr1 hr2] at hrate_le
  exact ⟨params, P, eps, δ, μ, v, 4, Ω, inferInstance, Pmeas, inferInstance,
    h1, h2, g, η, rfl, rfl, hP, heps, hδ, heps_Pδ, by omega, hμ0, hμ1, hv, hv_lt, htriple,
    hrate_le⟩

/-- **Erratum 1 Counterexample** (`main.tex`, Eqs.
`\eqref{eq_rateloss}`–`\eqref{eq_delta_x}`, lines 231–240): for $P = 10$, $\epsilon = 2$,
$H_1 = 1/4$, $H_2 = 1/2$, $H_{2,Q} = 1/5$ ($\eta = 2/5$), and $B = 2, \delta = 1/5$, NOMA is
feasible ($q(H_1) = q(H_{2,Q}) = 1/5 = \epsilon / P$), yet inaccurate user ordering yields
$X_i = 1/30 < 2 = X_{i,q}$, so $\Delta X_{\mathrm{raw}} = -59/30 < 0$ and
$1 + P \Delta X_{\mathrm{raw}} = -56/3 < 0$. Taking
$\Delta X^+ = \max(\Delta X_{\mathrm{raw}}, 0) = 0$ restores
$\Delta R \le \log_2(1 + P \Delta X^+)$. -/
theorem erratum1_negative_raw_snrLoss_counterexample :
    ∃ (P eps H1 H2 H2Q δ : ℝ) (B : ℕ),
      0 < P ∧ 0 ≤ eps ∧ 0 ≤ H1 ∧ 0 ≤ H2Q ∧ H2Q ≤ H2 ∧ 1 ≤ B ∧ 0 < δ ∧
      nomaFeasible P eps H1 H2 (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ∧
      rawSnrLoss P eps H1 H2 H2Q
        (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) < 0 ∧
      1 + P * rawSnrLoss P eps H1 H2 H2Q
        (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) < 0 ∧
      rateLoss P eps H1 H2 H2Q
        (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
        Real.logb 2 (1 + P *
          snrLossPos P eps H1 H2 H2Q
            (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q)) := by
  refine ⟨10, 2, 1 / 4, 1 / 2, 1 / 5, 1 / 5, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by omega, by norm_num, ?_⟩
  have hq1 : uniformQuantizer 2 (1 / 5) (1 / 4 : ℝ) = 1 / 5 := by
    rw [uniformQuantizer_def]
    norm_num [Int.floor_eq_iff]
  have hq2 : uniformQuantizer 2 (1 / 5) (1 / 5 : ℝ) = 1 / 5 := by
    rw [uniformQuantizer_def]
    norm_num [Int.floor_eq_iff]
  have hfeas : nomaFeasible 10 2 (1 / 4) (1 / 2)
      (uniformQuantizer 2 (1 / 5) (1 / 4)) (uniformQuantizer 2 (1 / 5) (1 / 5)) := by
    rw [hq1, hq2, nomaFeasible_def]
    norm_num
  have hraw : rawSnrLoss 10 2 (1 / 4) (1 / 2) (1 / 5)
      (uniformQuantizer 2 (1 / 5) (1 / 4)) (uniformQuantizer 2 (1 / 5) (1 / 5)) = -59 / 30 := by
    rw [hq1, hq2]
    simp only [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      nomaPowerFactor_def]
    norm_num
  refine ⟨hfeas, ?_, ?_,
    rateLoss_le_logb_one_add_mul_snrLossPos (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [hraw]; norm_num
  · rw [hraw]; norm_num

/-- **Erratum 2 Counterexample** (`main.tex`, Eq. `\eqref{eq:DXII}`,
line 271, and Appendix A, Eq. `\eqref{eq_XIID_new}`, line 384): for $L_1 = 1/2 \in (0, 1)$ and
$\delta = 1/2 > 0$, omitting the $1 / L_1$ prefactor in Region II.D strictly underestimates
$\int_\delta^\infty (\delta / h_1) \frac{1}{L_1} e^{-h_1/L_1} \, dh_1 =
(\delta / L_1) \mathrm{E}_1(\delta / L_1)$. -/
theorem erratum2_missing_inv_L1_counterexample :
    ∃ (L1 δ : ℝ),
      0 < L1 ∧ L1 < 1 ∧ 0 < δ ∧
      δ * Real.expIntegralE1 (δ / L1) < (δ / L1) * Real.expIntegralE1 (δ / L1) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  have hE1 : 0 < Real.expIntegralE1 ((1 / 2 : ℝ) / (1 / 2)) := Real.expIntegralE1_pos (by norm_num)
  nlinarith

/-- **Erratum 3 Counterexample** (`main.tex`, Eq. `\eqref{eq:DXIII}`,
lines 282–288, and Appendix C, Eqs. `\eqref{DXIIIA_new}`, `\eqref{DXIIIB_new}`,
`\eqref{eq_DXIIICeta_new}`, lines 448–463): for $N = 2$ and $L_1 = L_2 = L_g = 1$,
$C_{12}^{\mathrm{paper}} = \frac{3}{2} C_{12}^{\mathrm{repaired}} \ne C_{12}^{\mathrm{repaired}}$,
and for $m = 2, u = 1$, the two-term expression $1 + u^m = 2$ strictly underestimates the full
Erlang polynomial $\sum_{k=0}^m u^k / k! = 5/2$. -/
theorem erratum3_constC12_and_tail_poly_counterexample :
    ∃ (N m : ℕ) (L1 L2 Lg u : ℝ),
      2 ≤ N ∧ Even N ∧ 0 < L1 ∧ 0 < L2 ∧ 0 < Lg ∧ 2 ≤ m ∧ 0 < u ∧
      constC12Repaired N L1 L2 Lg ≠ constC12Paper N L1 L2 Lg ∧
      1 + u ^ m < ∑ k ∈ Finset.range (m + 1), u ^ k / (k.factorial : ℝ) := by
  refine ⟨2, 2, 1, 1, 1, 1, by omega, ⟨1, rfl⟩,
    by norm_num, by norm_num, by norm_num, by omega, by norm_num, ?_, ?_⟩
  · rw [constC12Paper_eq_mul_constC12Repaired (by omega) ⟨1, rfl⟩]
    have hC12 : 0 < constC12Repaired 2 1 1 1 :=
      constC12Repaired_pos (by omega) (by norm_num) 1 1
    have hC2 : risScaleC2 1 1 = 1 := by
      rw [risScaleC2_def]; norm_num
    rw [hC2]
    intro heq
    have hfac : (3 * (2 : ℝ) * 1 / 4) = 1 :=
      mul_right_cancel₀ hC12.ne' (by linarith)
    norm_num at hfac
  · simp [Finset.sum_range_succ, Nat.factorial]

/-- **Erratum 1 Strictly-Feasible Counterexample** (`main.tex`,
Section IV, Eqs. `\eqref{eq_rateloss}`–`\eqref{eq_delta_x}`, lines 231–240): for $P = 10$,
$\epsilon = 2$, $H_1 = 1$, $H_2 = 2$, $H_{2,Q} = 1$, $\delta = 1$, and $B = 2$, NOMA is feasible
and both full-CSI Problem (3) minimum-rate constraints hold (with User 2 strictly exceeding
$\log_2(1 + \epsilon)$), yet inaccurate quantized ordering ($q(H_1) = q(H_{2,Q}) = 1$) yields
$\Delta X_{\mathrm{raw}} = -22 / 15 < 0$ and $1 + P \Delta X_{\mathrm{raw}} = -41 / 3 < 0$. -/
theorem erratum1_strictly_feasible_negative_raw_snrLoss_counterexample :
    ∃ (P eps H1 H2 H2Q δ : ℝ) (B : ℕ),
      0 < P ∧ 0 ≤ eps ∧ 0 ≤ H1 ∧ H1 < H2 ∧ 0 ≤ H2Q ∧ H2Q ≤ H2 ∧ 1 ≤ B ∧ 0 < δ ∧
      nomaFeasible P eps H1 H2 (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ∧
      Real.logb 2 (1 + eps) ≤
        nomaRate P ((1 - nomaPowerFactor P eps H1) * H1) (nomaPowerFactor P eps H1 * H1) ∧
      Real.logb 2 (1 + eps) < nomaRate P (nomaPowerFactor P eps H1 * H2) 0 ∧
      rawSnrLoss P eps H1 H2 H2Q
        (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) < 0 ∧
      1 + P * rawSnrLoss P eps H1 H2 H2Q
        (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) < 0 ∧
      rateLoss P eps H1 H2 H2Q
        (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ≤
        Real.logb 2 (1 + P *
          snrLossPos P eps H1 H2 H2Q
            (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q)) := by
  refine ⟨10, 2, 1, 2, 1, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, by norm_num, ?_⟩
  have hq1 : uniformQuantizer 2 (1 : ℝ) 1 = 1 := by
    rw [uniformQuantizer_def]
    norm_num [Int.floor_eq_iff]
  have hfeas : nomaFeasible 10 2 1 2
      (uniformQuantizer 2 1 1) (uniformQuantizer 2 1 1) := by
    rw [hq1, nomaFeasible_def]
    norm_num
  have hweak : Real.logb 2 (1 + (2 : ℝ)) ≤
      nomaRate 10 ((1 - nomaPowerFactor 10 2 1) * 1) (nomaPowerFactor 10 2 1 * 1) := by
    rw [nomaRate_weak_eq (by norm_num) (by norm_num) (by norm_num)]
  have hstrong : Real.logb 2 (1 + (2 : ℝ)) < nomaRate 10 (nomaPowerFactor 10 2 1 * 2) 0 := by
    rw [nomaRate_def, nomaPowerFactor_def]
    refine Real.logb_lt_logb (by norm_num) (by norm_num) ?_
    norm_num
  have hraw : rawSnrLoss 10 2 1 2 1
      (uniformQuantizer 2 1 1) (uniformQuantizer 2 1 1) = -22 / 15 := by
    rw [hq1]
    simp only [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def,
      nomaPowerFactor_def]
    norm_num
  refine ⟨hfeas, hweak, hstrong, ?_, ?_,
    rateLoss_le_logb_one_add_mul_snrLossPos (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [hraw]; norm_num
  · rw [hraw]; norm_num

/-! ### Density Lower Bounds and Distributional Disproofs for Errata 2 and 3 -/

private lemma doubleRayleighPDF_lower_bound {c x : ℝ} (hc : 0 < c)
    (hx1 : c / 2 < x) (hx2 : x < 2 * c) :
    Real.exp (-6) / (2 * c) ≤ doubleRayleighPDF c c x := by
  have hx0 : 0 < x := by linarith
  rw [doubleRayleighPDF_def, ite_eq_left_iff.mpr (absurd hx0)]
  have hint : IntegrableOn
      (fun u : ℝ ↦ (2 * x / (c * c * u)) * Real.exp (-(u / c + x ^ 2 / (c * u)))) (Ioi 0) :=
    integrableOn_doubleRayleighKernel hc hc hx0
  have hsub : Ioo c (2 * c) ⊆ Ioi (0 : ℝ) := fun _ hu ↦ hc.trans hu.1
  have hmono : ∫ u in Ioo c (2 * c),
        (2 * x / (c * c * u)) * Real.exp (-(u / c + x ^ 2 / (c * u))) ≤
      ∫ u in Ioi (0 : ℝ),
        (2 * x / (c * c * u)) * Real.exp (-(u / c + x ^ 2 / (c * u))) := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  have hconst_le : Real.exp (-6) / (2 * c) ≤
      ∫ u in Ioo c (2 * c),
        (2 * x / (c * c * u)) * Real.exp (-(u / c + x ^ 2 / (c * u))) := by
    have hval : ∫ _u in Ioo c (2 * c), (Real.exp (-6) / (2 * c ^ 2)) =
        Real.exp (-6) / (2 * c) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      field_simp [hc.ne']
      ring
    rw [← hval]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioo fun u ⟨hu1, hu2⟩ ↦ ?_
    have hu0 : 0 < u := hc.trans hu1
    have hfrac : 1 / (2 * c ^ 2) ≤ 2 * x / (c * c * u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp_arg : u / c + x ^ 2 / (c * u) ≤ 6 := by
      have h1 : u / c ≤ 2 := (div_le_iff₀ hc).2 (by linarith)
      have h2 : x ^ 2 / (c * u) ≤ 4 := by
        rw [div_le_iff₀ (mul_pos hc hu0)]
        nlinarith
      linarith
    have hexp_le : Real.exp (-6) ≤ Real.exp (-(u / c + x ^ 2 / (c * u))) :=
      Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-6) / (2 * c ^ 2)
        = (1 / (2 * c ^ 2)) * Real.exp (-6) := by ring
      _ ≤ (2 * x / (c * c * u)) * Real.exp (-(u / c + x ^ 2 / (c * u))) :=
          mul_le_mul hfrac hexp_le (Real.exp_nonneg _) (by positivity)
  exact hconst_le.trans hmono

private lemma doubleRayleighSumPDF_two_lower_bound {c z : ℝ} (hc : 0 < c)
    (hz1 : 3 / 2 * c < z) (hz2 : z < 17 / 10 * c) :
    3 * Real.exp (-12) / (40 * c) ≤ doubleRayleighSumPDF 2 c c z := by
  have hz0 : 0 < z := by linarith
  rw [doubleRayleighSumPDF_succ_succ 0,
    ite_eq_left_iff.mpr (absurd hz0), intervalIntegral.integral_of_le hz0.le]
  simp only [Nat.zero_add, doubleRayleighSumPDF_one]
  obtain ⟨M, hM_nn, hM⟩ := doubleRayleighPDF_le_const hc hc
  have hint : IntegrableOn
      (fun t : ℝ ↦ doubleRayleighPDF c c t * doubleRayleighPDF c c (z - t)) (Ioc 0 z) := by
    refine (integrableOn_const (C := M * M) (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_doubleRayleighPDF c c).mul
        ((measurable_doubleRayleighPDF c c).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_of_nonneg
      (mul_nonneg (doubleRayleighPDF_nonneg hc hc t) (doubleRayleighPDF_nonneg hc hc (z - t)))]
    exact mul_le_mul (hM t) (hM (z - t)) (doubleRayleighPDF_nonneg hc hc (z - t)) hM_nn
  have hsub : Ioc (6 / 10 * c) (9 / 10 * c) ⊆ Ioc 0 z := fun t ⟨ht1, ht2⟩ ↦
    ⟨by linarith, by linarith⟩
  have hmono : ∫ t in Ioc (6 / 10 * c) (9 / 10 * c),
        doubleRayleighPDF c c t * doubleRayleighPDF c c (z - t) ≤
      ∫ t in Ioc 0 z, doubleRayleighPDF c c t * doubleRayleighPDF c c (z - t) := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    exact mul_nonneg (doubleRayleighPDF_nonneg hc hc t) (doubleRayleighPDF_nonneg hc hc (z - t))
  have hconst_le : 3 * Real.exp (-12) / (40 * c) ≤
      ∫ t in Ioc (6 / 10 * c) (9 / 10 * c),
        doubleRayleighPDF c c t * doubleRayleighPDF c c (z - t) := by
    have hval : ∫ _t in Ioc (6 / 10 * c) (9 / 10 * c), (Real.exp (-12) / (4 * c ^ 2)) =
        3 * Real.exp (-12) / (40 * c) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      field_simp [hc.ne']
      ring
    rw [← hval]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioc fun t ⟨ht1, ht2⟩ ↦ ?_
    have hf1 := doubleRayleighPDF_lower_bound hc (x := t) (by linarith) (by linarith)
    have hf2 := doubleRayleighPDF_lower_bound hc (x := z - t) (by linarith) (by linarith)
    calc Real.exp (-12) / (4 * c ^ 2)
        = (Real.exp (-6) / (2 * c)) * (Real.exp (-6) / (2 * c)) := by
          have hexp : Real.exp (-6) * Real.exp (-6) = Real.exp (-12) := by
            rw [← Real.exp_add]; norm_num
          field_simp [hc.ne']
          linarith
      _ ≤ doubleRayleighPDF c c t * doubleRayleighPDF c c (z - t) :=
          mul_le_mul hf1 hf2 (by positivity) (doubleRayleighPDF_nonneg hc hc t)
  exact hconst_le.trans hmono

private lemma risMaxGainPDF_two_lower_bound {c h : ℝ} (hc : 0 < c)
    (hh1 : 9 / 4 * c ^ 2 < h) (hh2 : h < 5 / 2 * c ^ 2) :
    3 * Real.exp (-12) / (160 * c ^ 2) ≤ risMaxGainPDF 2 c c h := by
  have hh0 : 0 < h := lt_trans (by positivity) hh1
  rw [risMaxGainPDF_of_pos 2 c c hh0]
  have hz1 : 3 / 2 * c < Real.sqrt h := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  have hz2 : Real.sqrt h < 17 / 10 * c := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have hz_lt2 : Real.sqrt h < 2 * c := by linarith
  have hpdf := doubleRayleighSumPDF_two_lower_bound hc hz1 hz2
  have hden_pos : 0 < 2 * Real.sqrt h := by positivity
  calc 3 * Real.exp (-12) / (160 * c ^ 2)
      = (3 * Real.exp (-12) / (40 * c)) / (4 * c) := by
        field_simp [hc.ne']
        ring
    _ ≤ doubleRayleighSumPDF 2 c c (Real.sqrt h) / (2 * Real.sqrt h) :=
        div_le_div₀ (doubleRayleighSumPDF_nonneg 2 hc hc _) hpdf hden_pos (by linarith)

private lemma integrableOn_Ioc_risMaxGainPDF_two {c : ℝ} (hc : 0 < c) :
    IntegrableOn (risMaxGainPDF 2 c c) (Ioc (9 / 4 * c ^ 2) (5 / 2 * c ^ 2)) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have h0 := integrableOn_Ioc_zpow_mul_risMaxGainPDF (N := 2) le_rfl ⟨1, rfl⟩ hc hc
    (by positivity : 0 ≤ 5 / 2 * c ^ 2) (p := 0) (by omega)
  simpa using h0.mono_set (fun (_ : ℝ) (hh : _ ∈ Ioc _ _) ↦ ⟨by linarith [hh.1, hc2], hh.2⟩)

private lemma integral_Ioc_risMaxGainPDF_two_lower_bound {c : ℝ} (hc : 0 < c) :
    3 * Real.exp (-12) / 640 ≤
      ∫ h in Ioc (9 / 4 * c ^ 2) (5 / 2 * c ^ 2), risMaxGainPDF 2 c c h := by
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hval : ∫ _h in Ioo (9 / 4 * c ^ 2) (5 / 2 * c ^ 2),
      (3 * Real.exp (-12) / (160 * c ^ 2)) = 3 * Real.exp (-12) / 640 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul]
    field_simp [hc.ne']
    ring
  rw [← hval]
  exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    ((integrableOn_Ioc_risMaxGainPDF_two hc).mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo fun h ⟨hh1, hh2⟩ ↦ risMaxGainPDF_two_lower_bound hc hh1 hh2

private lemma integral_prod_exp_ris_ge_rect {L1 L2 Lg m : ℝ}
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hLg : 0 < Lg)
    {g : ℝ → ℝ → ℝ}
    (hg_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((expMeasure (1 / L1)).prod (risGainMeasure 2 L2 Lg)))
    (hg_nn : ∀ h1 h2, 0 ≤ g h1 h2)
    {s1 s2 : Set ℝ} (hs1 : MeasurableSet s1) (hs2 : MeasurableSet s2)
    (hs1_sub : s1 ⊆ Ioi 0) (hs2_int : IntegrableOn (risMaxGainPDF 2 L2 Lg) s2)
    (hlb : ∀ h1 ∈ s1, ∀ h2 ∈ s2, m ≤ g h1 h2) :
    m * (∫ h1 in s1, (1 / L1) * Real.exp (-h1 / L1)) *
        (∫ h2 in s2, risMaxGainPDF 2 L2 Lg h2) ≤
      ∫ p : ℝ × ℝ, g p.1 p.2 ∂((expMeasure (1 / L1)).prod (risGainMeasure 2 L2 Lg)) := by
  have hr : 0 < 1 / L1 := by positivity
  have : IsProbabilityMeasure (expMeasure (1 / L1)) := isProbabilityMeasure_expMeasure hr
  have : IsFiniteMeasure (risGainMeasure 2 L2 Lg) :=
    isFiniteMeasure_risGainMeasure le_rfl ⟨1, rfl⟩ hL2 hLg
  let μ1 := expMeasure (1 / L1)
  let μ2 := risGainMeasure 2 L2 Lg
  have hμ2_s2 : μ2.real s2 = ∫ h2 in s2, risMaxGainPDF 2 L2 Lg h2 := by
    rw [Measure.real_def]
    dsimp [μ2]
    rw [risGainMeasure_def, withDensity_apply _ hs2,
      ← ofReal_integral_eq_lintegral_ofReal hs2_int
        (Filter.Eventually.of_forall (risMaxGainPDF_nonneg 2 hL2 hLg)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs2 fun h2 _ ↦ risMaxGainPDF_nonneg 2 hL2 hLg h2)]
  have hμ1_s1 : μ1.real s1 = ∫ h1 in s1, (1 / L1) * Real.exp (-h1 / L1) := by
    have h1 : μ1.real s1 = ∫ h1, s1.indicator (fun _ ↦ (1 : ℝ)) h1 ∂μ1 := by
      rw [integral_indicator_const _ hs1, smul_eq_mul, mul_one]
    rw [h1]
    dsimp [μ1]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
    have hrew : ∫ h1 in Ioi (0 : ℝ),
          ((1 / L1) * Real.exp (-(1 / L1 * h1))) • s1.indicator (fun _ ↦ (1 : ℝ)) h1 =
        ∫ h1 in Ioi (0 : ℝ), s1.indicator (fun h1 ↦ (1 / L1) * Real.exp (-h1 / L1)) h1 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun h1 _ ↦ ?_
      rw [smul_eq_mul]
      by_cases hh1 : h1 ∈ s1
      · rw [Set.indicator_of_mem hh1, Set.indicator_of_mem hh1, mul_one]
        congr 2; ring
      · rw [Set.indicator_of_notMem hh1, Set.indicator_of_notMem hh1, mul_zero]
    rw [hrew, integral_indicator hs1, Measure.restrict_restrict hs1, inter_eq_left.2 hs1_sub]
  rw [integral_prod (fun p : ℝ × ℝ ↦ g p.1 p.2) hg_int]
  set C : ℝ := m * μ2.real s2
  have hlhs : m * (∫ h1 in s1, (1 / L1) * Real.exp (-h1 / L1)) *
        (∫ h2 in s2, risMaxGainPDF 2 L2 Lg h2) =
      ∫ h1, s1.indicator (fun _ ↦ C) h1 ∂μ1 := by
    rw [integral_indicator_const _ hs1, smul_eq_mul, hμ1_s1, ← hμ2_s2]
    dsimp [C]
    ring
  rw [hlhs]
  refine integral_mono_ae ((integrable_const C).indicator hs1) hg_int.integral_prod_left ?_
  filter_upwards [hg_int.prod_right_ae] with h1 hh1_int
  by_cases hh1 : h1 ∈ s1
  · rw [Set.indicator_of_mem hh1]
    calc C = ∫ _h2 in s2, m ∂μ2 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ h2 in s2, g h1 h2 ∂μ2 :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ2 s2))
            hh1_int.integrableOn hs2 fun h2 hh2 ↦ hlb h1 hh1 h2 hh2
      _ ≤ ∫ h2, g h1 h2 ∂μ2 :=
          setIntegral_le_integral hh1_int (Filter.Eventually.of_forall fun h2 ↦ hg_nn h1 h2)
  · rw [Set.indicator_of_notMem hh1]
    exact integral_nonneg fun h2 ↦ hg_nn h1 h2

private lemma risConstC1_two_lt_eight : risConstC1 2 < 8 := by
  rw [risConstC1_eq_pi_pow_div_gamma]
  have hG : Real.Gamma ((3 * (2 : ℕ) : ℝ) / 2) = 2 := by
    have h3 : ((3 * (2 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG]
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  nlinarith

private lemma exp_neg_fourteen_gt : (1 : ℝ) / (3 : ℝ) ^ 14 < Real.exp (-14) := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he14 : Real.exp 14 < (3 : ℝ) ^ 14 := by
    have hpow : Real.exp 14 = (Real.exp 1) ^ 14 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos 14) he14

private lemma regionIID_integral_lower_bound {c : ℝ} (hc : 0 < c) :
    9 / 10240 * Real.exp (-14) * c ^ 2 ≤
      ∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIID 2 (c ^ 2)) (1 / c ^ 2) 1 2 (c ^ 2)
        p.1 p.2 (1 * p.2) ∂((expMeasure (1 / c ^ 2)).prod (risGainMeasure 2 c c)) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hP : 0 < (1 : ℝ) / c ^ 2 := by positivity
  let s1 : Set ℝ := Ioo (3 / 2 * c ^ 2) (2 * c ^ 2)
  let s2 : Set ℝ := Ioc (9 / 4 * c ^ 2) (5 / 2 * c ^ 2)
  have hg_int := integrable_regional_prod12 (N := 2) le_rfl ⟨1, rfl⟩ hc2 hc hc hP
    (by norm_num : (0 : ℝ) ≤ 1) hc2 (by omega : 1 ≤ 2) zero_lt_one le_rfl
    (measurableSet_regionIID 2 (c ^ 2))
  have hlb : ∀ h1 ∈ s1, ∀ h2 ∈ s2,
      3 / 8 * c ^ 2 ≤
        regionalSnrLossPos (RegionIID 2 (c ^ 2)) (1 / c ^ 2) 1 2 (c ^ 2) h1 h2 (1 * h2) := by
    intro h1 ⟨hh1_lo, hh1_hi⟩ h2 ⟨hh2_lo, hh2_hi⟩
    rw [one_mul]
    have hq1 : uniformQuantizer 2 (c ^ 2) h1 = c ^ 2 := by
      rw [uniformQuantizer_of_nonneg_le (by linarith) (by linarith)]
      have hfl : ⌊h1 / c ^ 2⌋ = 1 := by
        rw [Int.floor_eq_iff, Int.cast_one]
        exact ⟨(le_div_iff₀ hc2).2 (by linarith), (div_lt_iff₀ hc2).2 (by linarith)⟩
      rw [hfl]; norm_num
    have hq2 : uniformQuantizer 2 (c ^ 2) h2 = 2 * c ^ 2 := by
      rw [uniformQuantizer_of_nonneg_le (by linarith) (by linarith)]
      have hfl : ⌊h2 / c ^ 2⌋ = 2 := by
        rw [Int.floor_eq_iff, Int.cast_ofNat]
        exact ⟨(le_div_iff₀ hc2).2 (by linarith), (div_lt_iff₀ hc2).2 (by linarith)⟩
      rw [hfl]; norm_num
    have hreg : RegionIID 2 (c ^ 2) h1 h2 h2 := by
      refine ⟨⟨by rw [hq1], by rw [hq2]; linarith, by rw [hq2]; linarith⟩, by linarith,
        by rw [hq1, hq2]; linarith⟩
    rw [regionalSnrLossPos_of_pos hreg, snrLossPos_def]
    refine le_trans ?_ (le_max_left _ _)
    have hfeas : nomaFeasible (1 / c ^ 2) 1 h1 h2
        (uniformQuantizer 2 (c ^ 2) h1) (uniformQuantizer 2 (c ^ 2) h2) := by
      rw [hq1, hq2, nomaFeasible_def, min_eq_left (by linarith), min_eq_left (by linarith)]
      exact ⟨hc2, by rw [one_div_mul_eq_div, le_div_iff₀ hc2]; linarith,
        by rw [one_div_mul_cancel hc2.ne']⟩
    rw [snrLoss_def, ite_eq_left_iff.mpr (absurd hfeas), rawSnrLoss_def,
      strongUserSNR_def, rawQuantizedStrongUserSNR_def, hq1, hq2]
    have h12 : h1 < h2 := by linarith
    have hq12 : c ^ 2 < 2 * c ^ 2 := by linarith
    simp only [not_le.2 h12, not_le.2 hq12, h12, ↓reduceIte]
    have hβ_q1 : nomaPowerFactor (1 / c ^ 2) 1 (c ^ 2) = 0 := by
      rw [nomaPowerFactor_def, one_div_mul_cancel hc2.ne']; norm_num
    have hβ_lo : 1 / 6 ≤ nomaPowerFactor (1 / c ^ 2) 1 h1 := by
      have hβ_at : nomaPowerFactor (1 / c ^ 2) 1 (3 / 2 * c ^ 2) = 1 / 6 := by
        rw [nomaPowerFactor_def]; field_simp [hc.ne']; ring
      rw [← hβ_at]
      exact nomaPowerFactor_mono (eps := 1) hP (by norm_num) (by positivity) hh1_lo.le
    rw [hβ_q1, zero_mul, sub_zero]
    nlinarith
  have hrect := integral_prod_exp_ris_ge_rect hc2 hc hc hg_int
    (fun h1 h2 ↦ regionalSnrLossPos_nonneg _ _ _ _ _ _ _ _)
    measurableSet_Ioo measurableSet_Ioc
    (fun (_ : ℝ) (hh1 : _ ∈ Ioo _ _) ↦ lt_trans (by positivity) hh1.1)
    (integrableOn_Ioc_risMaxGainPDF_two hc) hlb
  have hI1_ge : Real.exp (-2) / 2 ≤ ∫ h1 in s1, (1 / c ^ 2) * Real.exp (-h1 / c ^ 2) := by
    have hval : ∫ _h1 in s1, ((1 / c ^ 2) * Real.exp (-2)) = Real.exp (-2) / 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      field_simp [hc.ne']; ring
    rw [← hval]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((integrableOn_exp_pdf_Ioc (c ^ 2) (3 / 2 * c ^ 2) (2 * c ^ 2)).mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo fun h1 ⟨_, hh1_hi⟩ ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((le_div_iff₀ hc2).2 (by linarith)))
          (by positivity)
  have hexp : Real.exp (-2) * Real.exp (-12) = Real.exp (-14) := by
    rw [← Real.exp_add]; norm_num
  have h12 : (3 / 8 * c ^ 2) * (Real.exp (-2) / 2) ≤
      (3 / 8 * c ^ 2) * ∫ h1 in s1, (1 / c ^ 2) * Real.exp (-h1 / c ^ 2) :=
    mul_le_mul_of_nonneg_left hI1_ge (by positivity)
  have h123 := mul_le_mul h12 (integral_Ioc_risMaxGainPDF_two_lower_bound hc)
    (by positivity) (by positivity)
  calc 9 / 10240 * Real.exp (-14) * c ^ 2
      = (3 / 8 * c ^ 2) * (Real.exp (-2) / 2) * (3 * Real.exp (-12) / 640) := by
        rw [← hexp]; ring
    _ ≤ _ := h123.trans hrect

/-- **Erratum 2 Distributional Disproof** (`main.tex`, Appendix A,
Eq. `\eqref{eq_XIID_new}`, line 384): on the actual channel-gain product law
$\mathrm{Exp}(1 / L_1) \otimes \mu_{H_2}$ with $N = 2$ and deterministic $\eta = 1$, taking
$c = 10^{-6}$, $L_1 = \delta = c^2$, $L_2 = L_g = c$, $P = c^{-2}$, $\epsilon = 1$, and $B = 2$
makes the actual Region II.D expectation strictly exceed the printed bound
$C_5' \delta \sqrt{(2^B - 1)\delta}\,\mathrm{E}_1(\delta / L_1)$ (which omits the $1 / L_1$
prefactor). -/
theorem erratum2_regionIID_printed_bound_false :
    ∃ (L1 L2 Lg P eps δ : ℝ) (B : ℕ),
      0 < L1 ∧ 0 < L2 ∧ 0 < Lg ∧ 0 < P ∧ 0 ≤ eps ∧ 0 < δ ∧ 1 ≤ B ∧
      constC5' 2 L2 Lg * (δ * Real.sqrt ((((2 : ℝ) ^ B) - 1) * δ) *
        Real.expIntegralE1 (δ / L1)) <
        ∫ p : ℝ × ℝ, regionalSnrLossPos (RegionIID B δ) P eps B δ p.1 p.2 (1 * p.2)
          ∂((expMeasure (1 / L1)).prod (risGainMeasure 2 L2 Lg)) := by
  let c : ℝ := 1 / (10 : ℝ) ^ 6
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  refine ⟨c ^ 2, c, c, 1 / c ^ 2, 1, c ^ 2, 2,
    hc2, hc, hc, by positivity, by norm_num, hc2, by omega, ?_⟩
  have hC2 : risScaleC2 c c = c := by rw [risScaleC2_def, ← sq, Real.sqrt_sq hc.le]
  have hC5_le : constC5' 2 c c ≤ 12 * c := by
    rw [constC5'_def, hC2]
    norm_num [Nat.factorial]
    linarith [risConstC1_two_lt_eight]
  have hsqrt_le : Real.sqrt ((((2 : ℝ) ^ 2) - 1) * c ^ 2) ≤ 2 * c := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have hE1_le : Real.expIntegralE1 (c ^ 2 / c ^ 2) ≤ 1 := by
    rw [div_self hc2.ne']
    exact (Real.expIntegralE1_le_exp_neg_div zero_lt_one).trans
      (by rw [div_one, Real.exp_le_one_iff]; norm_num)
  have hE1_nn : 0 ≤ Real.expIntegralE1 (c ^ 2 / c ^ 2) :=
    (Real.expIntegralE1_pos (by positivity)).le
  have hrhs_le : constC5' 2 c c *
      (c ^ 2 * Real.sqrt ((((2 : ℝ) ^ 2) - 1) * c ^ 2) * Real.expIntegralE1 (c ^ 2 / c ^ 2)) ≤
      24 * c ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hc2.le
    have h2 := mul_le_mul h1 hE1_le hE1_nn (by positivity)
    have h3 := mul_le_mul hC5_le h2 (by positivity) (by positivity)
    linarith
  have hstrict : 24 * c ^ 4 < 9 / 10240 * Real.exp (-14) * c ^ 2 := by
    have hnum : (24 : ℝ) * c ^ 4 < 9 / 10240 * ((1 : ℝ) / (3 : ℝ) ^ 14) * c ^ 2 := by
      dsimp [c]; norm_num
    nlinarith [exp_neg_fourteen_gt, hc2]
  exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le hstrict (regionIID_integral_lower_bound hc))

private lemma superRegionIII_integral_lower_bound {c : ℝ} (hc : 0 < c)
    (h52 : 5 / 2 * c ^ 2 < 1) :
    3 / 2560 * Real.exp (-14) ≤
      ∫ p : ℝ × ℝ, regionalSnrLossPos (SuperRegionIII 2 (c ^ 2 / 3)) (1 / c ^ 2) 1 2 (c ^ 2 / 3)
        p.1 p.2 (1 * p.2) ∂((expMeasure (1 / 1)).prod (risGainMeasure 2 c c)) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hP : 0 < (1 : ℝ) / c ^ 2 := by positivity
  have hδ : 0 < c ^ 2 / 3 := by positivity
  have hD : (((2 : ℝ) ^ 2) - 1) * (c ^ 2 / 3) = c ^ 2 := by ring
  let s1 : Set ℝ := Ioc 1 2
  let s2 : Set ℝ := Ioc (9 / 4 * c ^ 2) (5 / 2 * c ^ 2)
  have hg_int := integrable_regional_prod12 (N := 2) le_rfl ⟨1, rfl⟩ zero_lt_one hc hc hP
    (by norm_num : (0 : ℝ) ≤ 1) hδ (by omega : 1 ≤ 2) zero_lt_one le_rfl
    (measurableSet_superRegionIII 2 (c ^ 2 / 3))
  have hlb : ∀ h1 ∈ s1, ∀ h2 ∈ s2,
      1 / 4 ≤ regionalSnrLossPos (SuperRegionIII 2 (c ^ 2 / 3)) (1 / c ^ 2) 1 2 (c ^ 2 / 3)
        h1 h2 (1 * h2) := by
    intro h1 ⟨hh1_lo, _⟩ h2 ⟨hh2_lo, hh2_hi⟩
    rw [one_mul]
    have hq1 : uniformQuantizer 2 (c ^ 2 / 3) h1 = c ^ 2 := by
      rw [uniformQuantizer_of_gt hδ (by rw [hD]; linarith), hD]
    have hq2 : uniformQuantizer 2 (c ^ 2 / 3) h2 = c ^ 2 := by
      rw [uniformQuantizer_of_gt hδ (by rw [hD]; linarith), hD]
    have hreg : SuperRegionIII 2 (c ^ 2 / 3) h1 h2 h2 :=
      ⟨by rw [hq1]; linarith, by rw [hq2, hD]⟩
    rw [regionalSnrLossPos_of_pos hreg, snrLossPos_def]
    refine le_trans ?_ (le_max_left _ _)
    have h21 : h2 ≤ h1 := by linarith
    have hfeas : nomaFeasible (1 / c ^ 2) 1 h1 h2
        (uniformQuantizer 2 (c ^ 2 / 3) h1) (uniformQuantizer 2 (c ^ 2 / 3) h2) := by
      rw [hq1, hq2, nomaFeasible_def, min_self, min_eq_right h21]
      exact ⟨hc2, by rw [one_div_mul_eq_div, le_div_iff₀ hc2]; linarith,
        by rw [one_div_mul_cancel hc2.ne']⟩
    rw [snrLoss_def, ite_eq_left_iff.mpr (absurd hfeas), rawSnrLoss_def,
      strongUserSNR_def, rawQuantizedStrongUserSNR_def, hq1, hq2]
    simp only [h21, le_rfl, ↓reduceIte]
    have hβ_q2 : nomaPowerFactor (1 / c ^ 2) 1 (c ^ 2) = 0 := by
      rw [nomaPowerFactor_def, one_div_mul_cancel hc2.ne']; norm_num
    have hβ_lo : 1 / 4 ≤ nomaPowerFactor (1 / c ^ 2) 1 h2 := by
      have hβ_at : nomaPowerFactor (1 / c ^ 2) 1 (9 / 4 * c ^ 2) = 5 / 18 := by
        rw [nomaPowerFactor_def]; field_simp [hc.ne']; ring
      have hmono := nomaPowerFactor_mono (eps := 1) hP (by norm_num) (by positivity) hh2_lo.le
      linarith
    rw [hβ_q2, zero_mul, sub_zero]
    nlinarith
  have hrect := integral_prod_exp_ris_ge_rect zero_lt_one hc hc hg_int
    (fun h1 h2 ↦ regionalSnrLossPos_nonneg _ _ _ _ _ _ _ _)
    measurableSet_Ioc measurableSet_Ioc (fun _ hh1 ↦ zero_lt_one.trans hh1.1)
    (integrableOn_Ioc_risMaxGainPDF_two hc) hlb
  have hI1_ge : Real.exp (-2) ≤ ∫ h1 in s1, (1 / (1 : ℝ)) * Real.exp (-h1 / 1) := by
    have hval : ∫ _h1 in s1, Real.exp (-2) = Real.exp (-2) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]; norm_num
    rw [← hval]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_exp_pdf_Ioc 1 1 2) measurableSet_Ioc fun h1 ⟨_, hh1_hi⟩ ↦ by
        simp only [div_one, one_mul]; exact Real.exp_le_exp.2 (by linarith)
  have hexp : Real.exp (-2) * Real.exp (-12) = Real.exp (-14) := by
    rw [← Real.exp_add]; norm_num
  have h12 := mul_le_mul_of_nonneg_left hI1_ge (by positivity : (0 : ℝ) ≤ 1 / 4)
  have h123 := mul_le_mul h12 (integral_Ioc_risMaxGainPDF_two_lower_bound hc)
    (by positivity) (by positivity)
  calc 3 / 2560 * Real.exp (-14)
      = (1 / 4 : ℝ) * Real.exp (-2) * (3 * Real.exp (-12) / 640) := by rw [← hexp]; ring
    _ ≤ _ := h123.trans hrect

/-- **Erratum 3 Distributional Disproof** (`main.tex`, Lemma 2,
Eq. `\eqref{eq:DXIII}`, lines 282–288, and Appendix C, Eq. `\eqref{DXIIIA_new}`, line 448): on the
actual channel-gain product law $\mathrm{Exp}(1 / L_1) \otimes \mu_{H_2}$ with $N = 2$ and
deterministic $\eta = 1$, taking $c = 10^{-15}$, $L_1 = 1$, $L_2 = L_g = c$, $\delta = c^2 / 3$,
$P = c^{-2}$, $\epsilon = 1$, and $B = 2$ makes the actual Super Region III expectation strictly
exceed the printed Lemma 2 bound (which uses $C_{12}^{\mathrm{paper}}$ and $1 + u^m$). -/
theorem erratum3_lemma2_printed_bound_false :
    ∃ (L1 L2 Lg P eps δ : ℝ) (B : ℕ),
      0 < L1 ∧ 0 < L2 ∧ 0 < Lg ∧ 0 < P ∧ 0 ≤ eps ∧ 0 < δ ∧ 1 ≤ B ∧
      let D : ℝ := (((2 : ℝ) ^ B) - 1) * δ
      let C2 : ℝ := risScaleC2 L2 Lg
      Real.exp (-2 * Real.sqrt D / C2) *
        (2 * constC11 2 L2 Lg * (1 + D / L1) *
            (1 + (2 * Real.sqrt (D / C2 ^ 2)) ^ ((3 * 2 + 2) / 2)) +
          constC12Paper 2 L1 L2 Lg *
            (1 + (2 * Real.sqrt (D / C2 ^ 2)) ^ ((3 * 2 - 2) / 2))) <
        ∫ p : ℝ × ℝ, regionalSnrLossPos (SuperRegionIII B δ) P eps B δ p.1 p.2 (1 * p.2)
          ∂((expMeasure (1 / L1)).prod (risGainMeasure 2 L2 Lg)) := by
  let c : ℝ := 1 / (10 : ℝ) ^ 15
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hc1 : c < 1 := by dsimp [c]; norm_num
  have h52 : 5 / 2 * c ^ 2 < 1 := by dsimp [c]; norm_num
  refine ⟨1, c, c, 1 / c ^ 2, 1, c ^ 2 / 3, 2,
    zero_lt_one, hc, hc, by positivity, by norm_num, by positivity, by omega, ?_⟩
  dsimp only
  have hD : (((2 : ℝ) ^ 2) - 1) * (c ^ 2 / 3) = c ^ 2 := by ring
  have hC2 : risScaleC2 c c = c := by rw [risScaleC2_def, ← sq, Real.sqrt_sq hc.le]
  have hC11_le : constC11 2 c c ≤ 30 * c := by
    rw [constC11_def, hC2]; norm_num [Nat.factorial]
    nlinarith [risConstC1_two_lt_eight, risConstC1_pos (N := 2) (by omega)]
  have hC12_le : constC12Paper 2 1 c c ≤ 3 * c := by
    rw [constC12Paper_def, hC2]; norm_num [Nat.factorial]
    linarith [risConstC1_two_lt_eight]
  have hrhs_le :
      Real.exp (-2 * Real.sqrt ((((2 : ℝ) ^ 2) - 1) * (c ^ 2 / 3)) / risScaleC2 c c) *
        (2 * constC11 2 c c * (1 + (((2 : ℝ) ^ 2) - 1) * (c ^ 2 / 3) / 1) *
            (1 + (2 * Real.sqrt ((((2 : ℝ) ^ 2) - 1) * (c ^ 2 / 3) / risScaleC2 c c ^ 2)) ^
              ((3 * 2 + 2) / 2)) +
          constC12Paper 2 1 c c *
            (1 + (2 * Real.sqrt ((((2 : ℝ) ^ 2) - 1) * (c ^ 2 / 3) / risScaleC2 c c ^ 2)) ^
              ((3 * 2 - 2) / 2))) ≤ 2100 * c := by
    rw [hD, hC2, div_self hc2.ne', Real.sqrt_sq hc.le, Real.sqrt_one, div_one]
    have hexp_le : Real.exp (-2 * c / c) ≤ 1 := by
      rw [Real.exp_le_one_iff, show -2 * c / c = -2 by field_simp [hc.ne']]; norm_num
    have hpow1 : (1 + (2 * (1 : ℝ)) ^ ((3 * 2 + 2) / 2)) = 17 := by norm_num
    have hpow2 : (1 + (2 * (1 : ℝ)) ^ ((3 * 2 - 2) / 2)) = 5 := by norm_num
    have hC11_nn : 0 ≤ constC11 2 c c := (constC11_pos (by omega) hc hc).le
    have hC12_nn : 0 ≤ constC12Paper 2 1 c c := (constC12Paper_pos (by omega) zero_lt_one hc hc).le
    have hinner : 2 * constC11 2 c c * (1 + c ^ 2) *
          (1 + (2 * (1 : ℝ)) ^ ((3 * 2 + 2) / 2)) +
        constC12Paper 2 1 c c * (1 + (2 * (1 : ℝ)) ^ ((3 * 2 - 2) / 2)) ≤ 2100 * c := by
      rw [hpow1, hpow2]; nlinarith
    exact (mul_le_of_le_one_left (by positivity) hexp_le).trans hinner
  have hstrict : 2100 * c < 3 / 2560 * Real.exp (-14) := by
    have hnum : (2100 : ℝ) * c < 3 / 2560 * ((1 : ℝ) / (3 : ℝ) ^ 14) := by dsimp [c]; norm_num
    nlinarith [exp_neg_fourteen_gt]
  exact lt_of_le_of_lt hrhs_le
    (lt_of_lt_of_le hstrict (superRegionIII_integral_lower_bound hc h52))

end Papers.arxiv_2301_13243
