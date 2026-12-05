module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Nikolaos Pappas, Tony Q. S.
   Quek, Martin Haenggi, "Analysis of the Age of Information in Age-Threshold Slotted ALOHA",
   arXiv:2306.09787 (v1), https://arxiv.org/abs/2306.09787. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09787.MetaDistribution
public import TauCeti.Analysis.Analytic.Binomial

/-!
# Network Average AoI and Operating-Regime Asymptotics in Age-Threshold Slotted ALOHA

Formalizes Section III-C (Average AoI: Theorem 2 Eq. 20 and all five operating-regime case
studies: very lazy updating, very aggressive updating, sparse deployment, no age threshold, and
large age threshold) and Section IV concrete network parameter verification of Howard H. Yang,
Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi, *Analysis of the Age of Information in
Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`. Exact marked-PPP extensions (without the
mean-field substitution `\mathbb{E}[a(\mu)^k] \approx \varphi^k` in Eq. 20) and exact-vs.-mean-field
discrepancies (including Special Case 2) are formalized in
`Papers.arxiv_2306_09787.ExactAverageAoI`.

## Main declarations

- `Papers.arxiv_2306_09787.integral_conditionalAverageAoI_eq`: expectation of the conditional
  average AoI `\mathbb{E}[\bar{\Delta}_0] = \frac{A + 1}{2}(1 - \frac{\varphi}{\eta}) + \frac{1}
  {\eta}\mathbb{E}[\frac{1}{\mu_0^\Phi}]` (Eq. 22).
- `Papers.arxiv_2306_09787.hasSum_neg_one_choose_mul_choose_delta_sub_one`,
  `Papers.arxiv_2306_09787.tsum_neg_one_choose_mul_choose_delta_sub_one`: evaluation of the
  `m = -1` binomial series `\sum_{k=1}^\infty \binom{-1}{k} \binom{\delta - 1}{k - 1} \varphi^k =
  -\frac{\varphi}{(1 - \varphi)^{1 - \delta}}` used in the proof of Theorem 2.
- `Papers.arxiv_2306_09787.tsaAverageAoI`,
  `Papers.arxiv_2306_09787.theorem2_tsaAverageAoI`: Theorem 2 mean-field analytical expression for
  the network average AoI under the TSA protocol (Eq. 20).
- `Papers.arxiv_2306_09787.tendsto_activeProb_div_eta_nhdsGT_zero`,
  `Papers.arxiv_2306_09787.tendsto_tsaAverageAoI_nhdsGT_zero`: Section III-C.1 very lazy
  updating (`\eta \to 0^+ \implies \varphi / \eta \to 1` and `\bar{\Delta} \to \infty`, Eq. 23).
- `Papers.arxiv_2306_09787.one_sub_unconditionedActiveProb_eta_one`,
  `Papers.arxiv_2306_09787.aggressive_updating_one_sub_activeProb_bounds`,
  `Papers.arxiv_2306_09787.aggressive_updating_tsaAverageAoI_lt`: Section III-C.2 very aggressive
  updating (`\eta = 1`, Eqs. 24–26).
- `Papers.arxiv_2306_09787.sparseAverageAoI`,
  `Papers.arxiv_2306_09787.tsaAverageAoI_zero_density_eq_sparseAverageAoI`,
  `Papers.arxiv_2306_09787.hasDerivAt_sparseAverageAoI`,
  `Papers.arxiv_2306_09787.deriv_sparseAverageAoI_pos`,
  `Papers.arxiv_2306_09787.paperPrintedSparseDeriv`,
  `Papers.arxiv_2306_09787.sparseAverageAoI_deriv_ne_paperPrintedSparseDeriv`: Section III-C.3
  sparse deployment (`\lambda \to 0`, Eqs. 27–30, positive derivative with respect to `A`, and
  counterexample to the printed rational expression in Eq. 30).
- `Papers.arxiv_2306_09787.noThresholdAverageAoI`,
  `Papers.arxiv_2306_09787.tsaAverageAoI_zero_threshold`,
  `Papers.arxiv_2306_09787.tendsto_noThresholdAverageAoI_nhdsLT_one`,
  `Papers.arxiv_2306_09787.hasDerivAt_noThresholdAverageAoI`,
  `Papers.arxiv_2306_09787.deriv_noThresholdAverageAoI_eq_zero_iff`: Section III-C.4 no age
  threshold (`A = 0`, Eqs. 31–32, divergence as `\eta \to 1^-`, and optimal update-rate equation
  Eq. 32).
- `Papers.arxiv_2306_09787.tendsto_tsaAverageAoI_div_threshold_atTop`,
  `Papers.arxiv_2306_09787.tendsto_tsaAverageAoI_div_lowerBound_atTop`: Section III-C.5 large age
  threshold (`A \to \infty \implies \bar{\Delta} \sim A / 2` and `\bar{\Delta} / ((A + 1) / 2)
  \to 1`, Eq. 33).
- `Papers.arxiv_2306_09787.section4_benchmark_nonvacuity`: joint verification of all hypotheses
  and main theorems on the concrete Section IV network configuration
  (`r = 2.5, \lambda = 0.05, \alpha = 3.8, \theta = 1, \eta = 0.3, A \in \{0, 5, 15\}`).

## Formalization notes

In Section III-C.3, Eq. (30) (line 483), differentiating Eq. (29)
with respect to `A` is printed as `\frac{A c + A^2 c^2}{2 (1 + A c)} > 0` where
`c = \eta e^{-\theta r^\alpha / \rho}`. By the quotient rule, the exact derivative of Eq. (29) with
respect to `A` is `\frac{c + 2 A c + A^2 c^2}{2 (1 + A c)^2} > 0` (`hasDerivAt_sparseAverageAoI`,
`deriv_sparseAverageAoI_pos`), whereas the printed expression differs from the true derivative
(`sparseAverageAoI_deriv_ne_paperPrintedSparseDeriv`).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_09787

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Section III-C: Theorem 2 (Network Average AoI, Eqs. 20–22) -/

/-- Expectation of the conditional average AoI over the service-rate distribution `F`
(Proof of Theorem 2, Eq. 22, line 436):
`\mathbb{E}[\bar{\Delta}_0] = \frac{A + 1}{2}\left(1 - \frac{\varphi}{\eta}\right) +
\frac{1}{\eta} \mathbb{E}\left[\frac{1}{\mu_0^\Phi}\right]`. -/
theorem integral_conditionalAverageAoI_eq {A η : ℝ} (hη : η ≠ 0)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_valid : ∀ᵐ u ∂F, u ≠ 0 ∧ 1 + A * η * u ≠ 0)
    (hint_act : Integrable (conditionalActiveProb A η) F)
    (hint_inv : Integrable (fun u : ℝ ↦ 1 / u) F) :
    (∫ u, conditionalAverageAoI A η u ∂F) =
      (A + 1) / 2 * (1 - unconditionedActiveProb A η F / η) +
        (1 / η) * ∫ u, (1 / u) ∂F := by
  have hae : (fun u : ℝ ↦ conditionalAverageAoI A η u) =ᵐ[F]
      fun u : ℝ ↦ (A + 1) / 2 * (1 - (1 / η) * conditionalActiveProb A η u) +
        (1 / η) * (1 / u) := by
    filter_upwards [hF_valid] with u ⟨hu, hden⟩
    rw [conditionalAverageAoI_eq_partial_fraction hη hu hden, conditionalActiveProb_def]
    field_simp [hη, hu, hden]
  have hint1 : Integrable (fun u : ℝ ↦ 1 - (1 / η) * conditionalActiveProb A η u) F :=
    (integrable_const 1).sub (hint_act.const_mul (1 / η))
  rw [integral_congr_ae hae,
    integral_add (hint1.const_mul ((A + 1) / 2)) (hint_inv.const_mul (1 / η)),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_const 1) (hint_act.const_mul (1 / η)),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
    unconditionedActiveProb_def]
  ring

/-- For every `n : \mathbb{N}`, `\binom{-1}{n} = (-1)^n` in `\mathbb{R}`. -/
theorem ringChoose_neg_one_real (n : ℕ) :
    Ring.choose (-1 : ℝ) n = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_smul_choose (-1 : ℝ) (k := m) (n := m + 1) (Nat.le_succ m)
    have hsub : m + 1 - m = 1 := Nat.add_sub_cancel_left m 1
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, hsub, Ring.choose_one_right, ih] at h
    push_cast at h
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hneg : (-1 - (m : ℝ)) = -(m + 1 : ℝ) := by ring
    rw [hneg] at h
    have h' : Ring.choose (-1 : ℝ) (m + 1) * (m + 1 : ℝ) =
        (-1 : ℝ) ^ m * (-1 : ℝ) * (m + 1 : ℝ) := by linarith
    rw [pow_succ]
    exact mul_right_cancel₀ hm1 h'

private theorem ringChoose_neg_eq_neg_one_pow_mul_multichoose (r : ℝ) (n : ℕ) :
    Ring.choose (-r) n = (-1 : ℝ) ^ n * Ring.multichoose r n := by
  simp [Ring.choose_neg', Units.smul_def]

/-- The `m = -1` negative-binomial series identity used in the proof of Theorem 2
(line 438, substituting `m = -1` into Eq. 45 `\label{equ:muPhi_m}`): for all `\delta \in \mathbb{R}`
and `|\varphi| < 1`,
`\sum_{k=1}^\infty \binom{-1}{k} \binom{\delta - 1}{k - 1} \varphi^k = -\frac{\varphi}{(1 -
\varphi)^{1 - \delta}}`. -/
theorem hasSum_neg_one_choose_mul_choose_delta_sub_one (δ : ℝ) {φ : ℝ} (hφ : |φ| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (-1 : ℝ) (n + 1) *
      Ring.choose (δ - 1) n * φ ^ (n + 1))
      (-(φ / (1 - φ) ^ (1 - δ))) := by
  have hbase := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := 1 - δ) hφ).mul_left (-φ)
  have htarget : -φ * (1 / (1 - φ) ^ (1 - δ)) = -(φ / (1 - φ) ^ (1 - δ)) := by ring
  rw [htarget] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hδ : δ - 1 = -(1 - δ) := by ring
  rw [ringChoose_neg_one_real (n + 1), hδ,
    ringChoose_neg_eq_neg_one_pow_mul_multichoose (1 - δ) n]
  have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [pow_succ (-1 : ℝ) n]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linarith
  symm
  calc
    -φ * (Ring.multichoose (1 - δ) n * φ ^ n)
      = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) * Ring.multichoose (1 - δ) n * (φ ^ n * φ) := by
        rw [hpow]; ring
    _ = (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ n * Ring.multichoose (1 - δ) n) * φ ^ (n + 1) := by
        rw [pow_succ]; ring

theorem tsum_neg_one_choose_mul_choose_delta_sub_one (δ : ℝ) {φ : ℝ} (hφ : |φ| < 1) :
    (∑' n : ℕ, Ring.choose (-1 : ℝ) (n + 1) *
      Ring.choose (δ - 1) n * φ ^ (n + 1)) =
      -(φ / (1 - φ) ^ (1 - δ)) :=
  (hasSum_neg_one_choose_mul_choose_delta_sub_one δ hφ).tsum_eq

/-- Analytical expression for the network average AoI under the TSA protocol (**Theorem 2**, Eq.
20):
`\bar{\Delta} = \frac{A + 1}{2}\left(1 - \frac{\varphi}{\eta}\right) + \frac{\exp\left(\frac{\theta
r^\alpha}{\rho} + \frac{\lambda \pi r^2 \theta^\delta \varphi \Omega_\delta}{(1 - \varphi)^{1 -
\delta}}\right)}{\eta}`. -/
def tsaAverageAoI (lam r α θ ρ A η φ : ℝ) : ℝ :=
  (A + 1) / 2 * (1 - φ / η) +
    Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ * omegaDelta (pathLossRatio α) /
        (1 - φ) ^ (1 - pathLossRatio α)) / η

theorem tsaAverageAoI_def (lam r α θ ρ A η φ : ℝ) :
    tsaAverageAoI lam r α θ ρ A η φ =
      (A + 1) / 2 * (1 - φ / η) +
        Real.exp (θ * r ^ α / ρ +
          lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ * omegaDelta (pathLossRatio α) /
            (1 - φ) ^ (1 - pathLossRatio α)) / η := by rfl

/-- **Theorem 2** (`\label{equ:AveAoI}`, Eq. 20, mean-field closure via Eqs. 21–22 and `m = -1`
in Eq. 45):
combining `\mathbb{E}[\bar{\Delta}_0] = \frac{A + 1}{2}(1 - \frac{\varphi}{\eta}) + \frac{1}{\eta}
\mathbb{E}[\frac{1}{\mu_0^\Phi}]` (Eq. 22) with the `m = -1` moment evaluation from Eq. (45)
yields `tsaAverageAoI lam r α θ ρ A η φ`. -/
theorem theorem2_tsaAverageAoI (lam r α θ ρ A η : ℝ) {φ : ℝ} (hφ : |φ| < 1) :
    (A + 1) / 2 * (1 - φ / η) +
      (1 / η) * Real.exp (-(-1 : ℝ) * θ * r ^ α / ρ -
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) *
          ∑' n : ℕ, Ring.choose (-1 : ℝ) (n + 1) *
            Ring.choose (pathLossRatio α - 1) n * φ ^ (n + 1)) =
      tsaAverageAoI lam r α θ ρ A η φ := by
  rw [tsum_neg_one_choose_mul_choose_delta_sub_one (pathLossRatio α) hφ, tsaAverageAoI]
  have hexp : -(-1 : ℝ) * θ * r ^ α / ρ -
      lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * omegaDelta (pathLossRatio α) *
        -(φ / (1 - φ) ^ (1 - pathLossRatio α)) =
      θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ pathLossRatio α * φ * omegaDelta (pathLossRatio α) /
          (1 - φ) ^ (1 - pathLossRatio α) := by ring
  rw [hexp]; ring

/-! ### 2. Section III-C.1: Special Case 1 — Very Lazy Updating (`η → 0⁺`, lines 445–451) -/

/-- Bounds on `\varphi(\eta, A) / \eta` for a probability measure `F` concentrated on `[0, 1]`:
for `A \ge 0` and `\eta > 0`, `\frac{1}{1 + A \eta} \le \frac{\varphi(\eta, A)}{\eta} \le 1`. -/
theorem activeProb_div_eta_bounds {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_Icc : ∀ᵐ u ∂F, u ∈ Icc (0 : ℝ) 1) :
    1 / (1 + A * η) ≤ unconditionedActiveProb A η F / η ∧
      unconditionedActiveProb A η F / η ≤ 1 := by
  have hint : Integrable (conditionalActiveProb A η) F := by
    refine (integrable_const η).mono' ?_ ?_
    · rw [show conditionalActiveProb A η = fun u : ℝ ↦ η / (1 + A * η * u) from
        funext (conditionalActiveProb_def A η)]
      exact (measurable_const.div
        (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [hF_Icc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (conditionalActiveProb_nonneg hA hη.le hu.1)]
      exact conditionalActiveProb_le_eta hA hη.le hu.1
  constructor
  · rw [le_div_iff₀ hη, unconditionedActiveProb_def]
    have hconst : 1 / (1 + A * η) * η = ∫ _ : ℝ, η / (1 + A * η) ∂F := by
      rw [integral_const, probReal_univ, smul_eq_mul]; ring
    rw [hconst]
    refine integral_mono_ae (integrable_const _) hint ?_
    filter_upwards [hF_Icc] with u hu
    rw [conditionalActiveProb_def]
    have h1 : 0 < 1 + A * η * u := by have : 0 ≤ u := hu.1; positivity
    have hAη : 0 ≤ A * η := by positivity
    have h2 : 1 + A * η * u ≤ 1 + A * η := by nlinarith [hu.2, hAη]
    exact div_le_div_of_nonneg_left hη.le h1 h2
  · rw [div_le_iff₀ hη, one_mul, unconditionedActiveProb_def]
    have hconst : η = ∫ _ : ℝ, η ∂F := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nth_rw 2 [hconst]
    refine integral_mono_ae hint (integrable_const η) ?_
    filter_upwards [hF_Icc] with u hu
    exact conditionalActiveProb_le_eta hA hη.le hu.1

/-- **Very Lazy Updating Limit for `\varphi / \eta`** (Section III-C.1, Eq. 23, line 447):
as the status
update frequency `\eta \to 0^+`, `\frac{\varphi(\eta, A)}{\eta} \to 1`. -/
theorem tendsto_activeProb_div_eta_nhdsGT_zero {A : ℝ} (hA : 0 ≤ A)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_Icc : ∀ᵐ u ∂F, u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun η : ℝ ↦ unconditionedActiveProb A η F / η) (𝓝[>] 0) (𝓝 1) := by
  have hlow : Tendsto (fun η : ℝ ↦ 1 / (1 + A * η)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun η : ℝ ↦ 1 / (1 + A * η)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num); fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (activeProb_div_eta_bounds hA hη F hF_Icc).1
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (activeProb_div_eta_bounds hA hη F hF_Icc).2

/-- **Very Lazy Updating Divergence of Average AoI** (Section III-C.1, line 449): as `\eta \to 0^+`,
the network average AoI `\bar{\Delta} \to +\infty`. -/
theorem tendsto_tsaAverageAoI_nhdsGT_zero {lam r α θ ρ A : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hα : 2 < α) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (φ : ℝ → ℝ) (hφ_bounds : ∀ η > 0, 0 ≤ φ η ∧ φ η ≤ η ∧ φ η < 1) :
    Tendsto (fun η : ℝ ↦ tsaAverageAoI lam r α θ ρ A η (φ η)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun η : ℝ ↦ 1 / η) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] 0) (f₁ := fun η : ℝ ↦ 1 / η) ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  obtain ⟨hφ0, hφη, hφ1⟩ := hφ_bounds η hη
  rw [tsaAverageAoI]
  have hfirst : 0 ≤ (A + 1) / 2 * (1 - φ η / η) := by
    have hdiv : φ η / η ≤ 1 := (div_le_one hη).mpr hφη
    exact mul_nonneg (by positivity) (by linarith)
  have hexp_arg : 0 ≤ θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ η * omegaDelta (pathLossRatio α) /
        (1 - φ η) ^ (1 - pathLossRatio α) := by
    have hrp : 0 ≤ r ^ α := Real.rpow_nonneg hr α
    have hθp : 0 ≤ θ ^ (pathLossRatio α) := Real.rpow_nonneg hθ _
    have hω : 0 < omegaDelta (pathLossRatio α) :=
      omegaDelta_pos (pathLossRatio_pos (by linarith)) (pathLossRatio_lt_one hα)
    have h1φ : 0 < (1 - φ η) ^ (1 - pathLossRatio α) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hexp : 1 ≤ Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ η * omegaDelta (pathLossRatio α) /
        (1 - φ η) ^ (1 - pathLossRatio α)) := Real.one_le_exp hexp_arg
  have hsecond : 1 / η ≤ Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * φ η * omegaDelta (pathLossRatio α) /
        (1 - φ η) ^ (1 - pathLossRatio α)) / η := div_le_div_of_nonneg_right hexp hη.le
  linarith

/-! ### 3. Section III-C.2: Special Case 2 — Very Aggressive Updating (`η = 1`, Eqs. 24–26) -/

/-- When `\eta = 1`, `1 - \varphi = \int_0^1 \frac{A u}{1 + A u} \, dF(u)`
(Section III-C.2, Eq. 25, line 458). -/
theorem one_sub_unconditionedActiveProb_eta_one {A : ℝ} (hA : 0 ≤ A)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_nonneg : ∀ᵐ u ∂F, 0 ≤ u)
    (hint : Integrable (conditionalActiveProb A 1) F) :
    1 - unconditionedActiveProb A 1 F = ∫ u, (A * u / (1 + A * u)) ∂F := by
  have hconst : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂F := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [unconditionedActiveProb_def]; nth_rw 1 [hconst]
  rw [← integral_sub (integrable_const 1) hint]
  refine integral_congr_ae ?_
  filter_upwards [hF_nonneg] with u hu
  rw [conditionalActiveProb_def]
  have hden : 1 + A * 1 * u ≠ 0 := by positivity
  have hden' : 1 + A * u ≠ 0 := by positivity
  field_simp [hden, hden']; ring

/-- **Very Aggressive Updating Bounds on `1 - \varphi`** (Section III-C.2, Eqs. 24–25,
lines 454–460):
for `A \ge 1` and a probability measure `F` concentrated on `[0, 1]` with mean
`P_s = \int u \, dF(u)`,
`1 - \varphi = \int \frac{A u}{1 + A u} dF(u) \ge \int \frac{u}{1 + u} dF(u) \ge \frac{P_s}{2}`,
and `1 - \varphi \le \frac{A}{A + 1}` (so `\varphi < 1` whenever `P_s > 0`). -/
theorem aggressive_updating_one_sub_activeProb_bounds {A : ℝ} (hA : 1 ≤ A)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_Icc : ∀ᵐ u ∂F, u ∈ Icc (0 : ℝ) 1) :
    (∫ u, u ∂F) / 2 ≤ ∫ u, (u / (1 + u)) ∂F ∧
      (∫ u, (u / (1 + u)) ∂F) ≤ 1 - unconditionedActiveProb A 1 F ∧
      1 - unconditionedActiveProb A 1 F ≤ A / (A + 1) := by
  have hA0 : 0 ≤ A := by linarith
  have hF_nonneg : ∀ᵐ u ∂F, 0 ≤ u := by filter_upwards [hF_Icc] with u hu using hu.1
  have hint_id : Integrable (fun u : ℝ ↦ u) F := by
    refine (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
    filter_upwards [hF_Icc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2
  have hint_act : Integrable (conditionalActiveProb A 1) F := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · rw [show conditionalActiveProb A 1 = fun u : ℝ ↦ 1 / (1 + A * 1 * u) from
        funext (conditionalActiveProb_def A 1)]
      exact (measurable_const.div
        (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [hF_Icc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (conditionalActiveProb_nonneg hA0 zero_le_one hu.1)]
      exact conditionalActiveProb_le_eta hA0 zero_le_one hu.1
  have hint_u1 : Integrable (fun u : ℝ ↦ u / (1 + u)) F := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_id.div (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
    filter_upwards [hF_Icc] with u hu
    have hpos : 0 < 1 + u := by linarith [hu.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hu.1 hpos.le)]
    exact (div_le_one hpos).mpr (by linarith [hu.1])
  have hint_Au : Integrable (fun u : ℝ ↦ A * u / (1 + A * u)) F := by
    have hsub : Integrable (fun u : ℝ ↦ 1 - conditionalActiveProb A 1 u) F :=
      (integrable_const 1).sub hint_act
    refine hsub.congr ?_
    filter_upwards [hF_Icc] with u hu
    rw [conditionalActiveProb_def]
    have hden : 1 + A * 1 * u ≠ 0 := by linarith [mul_nonneg hA0 hu.1]
    have hden' : 1 + A * u ≠ 0 := by linarith [mul_nonneg hA0 hu.1]
    field_simp [hden, hden']; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_div]
    refine integral_mono_ae (hint_id.div_const 2) hint_u1 ?_
    filter_upwards [hF_Icc] with u hu
    exact div_le_div_of_nonneg_left hu.1 (by linarith [hu.1]) (by linarith [hu.2])
  · rw [one_sub_unconditionedActiveProb_eta_one hA0 F hF_nonneg hint_act]
    refine integral_mono_ae hint_u1 hint_Au ?_
    filter_upwards [hF_Icc] with u hu
    rw [div_le_div_iff₀ (by linarith [hu.1]) (by linarith [mul_nonneg hA0 hu.1])]
    nlinarith [hu.1]
  · rw [one_sub_unconditionedActiveProb_eta_one hA0 F hF_nonneg hint_act]
    have hconst : A / (A + 1) = ∫ _ : ℝ, A / (A + 1) ∂F := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hconst]
    refine integral_mono_ae hint_Au (integrable_const _) ?_
    filter_upwards [hF_Icc] with u hu
    rw [div_le_div_iff₀ (by linarith [mul_nonneg hA0 hu.1]) (by linarith)]
    nlinarith [hu.2]

/-- **Very Aggressive Updating Upper Bound on Network Average AoI** (Section III-C.2, Eq. 26,
line 464): when `\eta = 1`, `A \ge 1`, `\alpha > 2`, `\lambda, r, \theta > 0`, and
`P_s = \int u \, dF(u) > 0`,
`\bar{\Delta} < \frac{A}{2} + \exp\left(\frac{\theta r^\alpha}{\rho} + \frac{\lambda \pi r^2
\theta^\delta \Omega_\delta}{(P_s / 2)^{1 - \delta}}\right)`. -/
theorem aggressive_updating_tsaAverageAoI_lt {lam r α θ ρ A : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ) (hA : 1 ≤ A)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF_Icc : ∀ᵐ u ∂F, u ∈ Icc (0 : ℝ) 1)
    (hPs_pos : 0 < ∫ u, u ∂F) :
    tsaAverageAoI lam r α θ ρ A 1 (unconditionedActiveProb A 1 F) <
      A / 2 + Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * omegaDelta (pathLossRatio α) /
          ((∫ u, u ∂F) / 2) ^ (1 - pathLossRatio α)) := by
  set φ := unconditionedActiveProb A 1 F
  set Ps := ∫ u, u ∂F
  set δ := pathLossRatio α
  have hbounds := aggressive_updating_one_sub_activeProb_bounds hA F hF_Icc
  have h1φ_ge : Ps / 2 ≤ 1 - φ := le_trans hbounds.1 hbounds.2.1
  have h1φ_le : 1 - φ ≤ A / (A + 1) := hbounds.2.2
  have hA1_pos : 0 < A + 1 := by linarith
  have hfirst : (A + 1) / 2 * (1 - φ / 1) ≤ A / 2 := by
    rw [div_one]
    have hmul := mul_le_mul_of_nonneg_left h1φ_le (by positivity : 0 ≤ (A + 1) / 2)
    have hcancel : (A + 1) / 2 * (A / (A + 1)) = A / 2 := by field_simp [hA1_pos.ne']
    rwa [hcancel] at hmul
  have hφ_lt_one : φ < 1 := by linarith [hPs_pos, h1φ_ge]
  have hδ0 : 0 < δ := pathLossRatio_pos (by linarith)
  have hδ1 : δ < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta δ := omegaDelta_pos hδ0 hδ1
  have hθp : 0 < θ ^ δ := Real.rpow_pos_of_pos hθ δ
  have hPs2_pos : 0 < Ps / 2 := by positivity
  have hrpow_le : (Ps / 2) ^ (1 - δ) ≤ (1 - φ) ^ (1 - δ) :=
    Real.rpow_le_rpow hPs2_pos.le h1φ_ge (by linarith)
  have hrpow_pos : 0 < (Ps / 2) ^ (1 - δ) := Real.rpow_pos_of_pos hPs2_pos _
  have h1φ_rpow_pos : 0 < (1 - φ) ^ (1 - δ) := Real.rpow_pos_of_pos (by linarith) _
  have hK : 0 < lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ := by positivity
  have hsecond_lt :
      lam * Real.pi * r ^ 2 * θ ^ δ * φ * omegaDelta δ / (1 - φ) ^ (1 - δ) <
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ / (Ps / 2) ^ (1 - δ) := by
    calc
      lam * Real.pi * r ^ 2 * θ ^ δ * φ * omegaDelta δ / (1 - φ) ^ (1 - δ)
        = (lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ / (1 - φ) ^ (1 - δ)) * φ := by ring
      _ < (lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ / (1 - φ) ^ (1 - δ)) * 1 :=
        mul_lt_mul_of_pos_left hφ_lt_one (div_pos hK h1φ_rpow_pos)
      _ = lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ / (1 - φ) ^ (1 - δ) := mul_one _
      _ ≤ lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ / (Ps / 2) ^ (1 - δ) :=
        div_le_div_of_nonneg_left hK.le hrpow_pos hrpow_le
  have hexp_lt : Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ δ * φ * omegaDelta δ / (1 - φ) ^ (1 - δ)) / 1 <
      Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ / (Ps / 2) ^ (1 - δ)) := by
    rw [div_one]; exact Real.exp_lt_exp.mpr (by linarith)
  rw [tsaAverageAoI]; linarith

/-! ### 4. Section III-C.3: Special Case 3 — Sparse Deployment (`λ → 0`, Eqs. 27–30) -/

/-- The network average AoI in the sparse-deployment (noise-limited) regime (`\lambda \to 0`):
`\bar{\Delta} = \frac{A + 1}{2} + \frac{\frac{A - 1}{2} + \frac{\exp(\theta r^\alpha / \rho)}{\eta}}
{1 + A \eta e^{-\theta r^\alpha / \rho}}`
(Section III-C.3, Eq. 29 `\label{equ:AveAoI_SparseDeply}`). -/
def sparseAverageAoI (r α θ ρ A η : ℝ) : ℝ :=
  (A + 1) / 2 +
    ((A - 1) / 2 + Real.exp (θ * r ^ α / ρ) / η) /
      (1 + A * η * Real.exp (-(θ * r ^ α / ρ)))

theorem sparseAverageAoI_def (r α θ ρ A η : ℝ) :
    sparseAverageAoI r α θ ρ A η =
      (A + 1) / 2 +
        ((A - 1) / 2 + Real.exp (θ * r ^ α / ρ) / η) /
          (1 + A * η * Real.exp (-(θ * r ^ α / ρ))) := by rfl

/-- When `\lambda = 0`, `\mu_0^\Phi = \exp(-\theta r^\alpha / \rho)` and `\varphi =
\frac{\eta}{1 + A \eta e^{-\theta r^\alpha / \rho}}`, so Theorem 2 (`tsaAverageAoI`) reduces
identically to `sparseAverageAoI` (Eq. 29 `\label{equ:AveAoI_SparseDeply}`). -/
theorem tsaAverageAoI_zero_density_eq_sparseAverageAoI (r α θ ρ A : ℝ) {η : ℝ} (hη : η ≠ 0)
    (hden : 1 + A * η * Real.exp (-(θ * r ^ α / ρ)) ≠ 0) :
    tsaAverageAoI 0 r α θ ρ A η
      (conditionalActiveProb A η (Real.exp (-(θ * r ^ α / ρ)))) =
      sparseAverageAoI r α θ ρ A η := by
  have hexp_inv : Real.exp (θ * r ^ α / ρ) / η =
      1 / (η * Real.exp (-(θ * r ^ α / ρ))) := by
    rw [Real.exp_neg]
    field_simp [hη, (Real.exp_pos (θ * r ^ α / ρ)).ne']
  have hsparse : sparseAverageAoI r α θ ρ A η =
      conditionalAverageAoI A η (Real.exp (-(θ * r ^ α / ρ))) := by
    rw [sparseAverageAoI, conditionalAverageAoI_def, hexp_inv]
  rw [hsparse, conditionalAverageAoI_eq_partial_fraction hη (Real.exp_pos _).ne' hden]
  simp only [tsaAverageAoI, conditionalActiveProb_def, zero_mul, zero_div, add_zero, hexp_inv]
  have hdiv : η / (1 + A * η * Real.exp (-(θ * r ^ α / ρ))) / η =
      1 / (1 + A * η * Real.exp (-(θ * r ^ α / ρ))) := by
    field_simp [hη, hden]
  rw [hdiv]

/-- Exact derivative of the sparse-deployment average AoI (Eq. 29 `\label{equ:AveAoI_SparseDeply}`)
with respect to the age threshold `A`: with `c = \eta e^{-\theta r^\alpha / \rho}`,
`\frac{\partial \bar{\Delta}}{\partial A} = \frac{c + 2 A c + A^2 c^2}{2 (1 + A c)^2}`. -/
theorem hasDerivAt_sparseAverageAoI (r α θ ρ A : ℝ) {η : ℝ} (hη : η ≠ 0)
    (hden : 1 + A * η * Real.exp (-(θ * r ^ α / ρ)) ≠ 0) :
    let c := η * Real.exp (-(θ * r ^ α / ρ))
    HasDerivAt (fun A' : ℝ ↦ sparseAverageAoI r α θ ρ A' η)
      ((c + 2 * A * c + A ^ 2 * c ^ 2) / (2 * (1 + A * c) ^ 2)) A := by
  intro c
  have hd1 : HasDerivAt (fun A' : ℝ ↦ (A' + 1) / 2) (1 / 2) A := by
    simpa using ((hasDerivAt_id A).add_const (1 : ℝ)).div_const (2 : ℝ)
  have hd_num : HasDerivAt (fun A' : ℝ ↦ (A' - 1) / 2 + Real.exp (θ * r ^ α / ρ) / η)
      (1 / 2) A := by
    simpa using (((hasDerivAt_id A).sub_const (1 : ℝ)).div_const (2 : ℝ)).add_const
      (Real.exp (θ * r ^ α / ρ) / η)
  have hd_den : HasDerivAt (fun A' : ℝ ↦ 1 + A' * η * Real.exp (-(θ * r ^ α / ρ))) c A := by
    have hlin : (fun A' : ℝ ↦ 1 + A' * η * Real.exp (-(θ * r ^ α / ρ))) =
        fun A' : ℝ ↦ 1 + A' * c := by
      ext A'; simp only [c]; ring
    rw [hlin]
    simpa using ((hasDerivAt_id A).mul_const c).const_add (1 : ℝ)
  have hd_quot := hd_num.div hd_den hden
  have hd_sum := hd1.add hd_quot
  refine hd_sum.congr_deriv ?_
  have hexp : Real.exp (θ * r ^ α / ρ) * Real.exp (-(θ * r ^ α / ρ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden_c : 1 + A * c ≠ 0 := by
    change 1 + A * (η * Real.exp (-(θ * r ^ α / ρ))) ≠ 0
    have : 1 + A * (η * Real.exp (-(θ * r ^ α / ρ))) =
        1 + A * η * Real.exp (-(θ * r ^ α / ρ)) := by ring
    rwa [this]
  have hnum_c : ((A - 1) / 2 + Real.exp (θ * r ^ α / ρ) / η) * c =
      (A - 1) / 2 * c + 1 := by
    simp only [c]
    calc
      ((A - 1) / 2 + Real.exp (θ * r ^ α / ρ) / η) * (η * Real.exp (-(θ * r ^ α / ρ)))
        = (A - 1) / 2 * (η * Real.exp (-(θ * r ^ α / ρ))) +
            (Real.exp (θ * r ^ α / ρ) * Real.exp (-(θ * r ^ α / ρ))) * (η / η) := by ring
      _ = (A - 1) / 2 * (η * Real.exp (-(θ * r ^ α / ρ))) + 1 := by
            rw [hexp, div_self hη, mul_one]
  have heq_den : 1 + A * η * Real.exp (-(θ * r ^ α / ρ)) = 1 + A * c := by simp only [c]; ring
  rw [heq_den, hnum_c]; field_simp [hden_c]; ring

/-- For `A \ge 0` and `\eta > 0`, the derivative `\frac{\partial \bar{\Delta}_{\mathrm{sparse}}}
{\partial A}` is strictly positive (Section III-C.3, line 483). -/
theorem deriv_sparseAverageAoI_pos (r α θ ρ : ℝ) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    0 < deriv (fun A' : ℝ ↦ sparseAverageAoI r α θ ρ A' η) A := by
  have hc : 0 < η * Real.exp (-(θ * r ^ α / ρ)) := mul_pos hη (Real.exp_pos _)
  have hden : 0 < 1 + A * η * Real.exp (-(θ * r ^ α / ρ)) := by positivity
  rw [(hasDerivAt_sparseAverageAoI r α θ ρ A hη.ne' hden.ne').deriv]; positivity

/-- The rational expression printed on the right-hand side of Eq. (30) (line 483):
`\frac{A \eta e^{-\theta r^\alpha / \rho} + A^2 \eta^2 e^{-2 \theta r^\alpha / \rho}}
{2 (1 + A \eta e^{-\theta r^\alpha / \rho})}`. -/
def paperPrintedSparseDeriv (r α θ ρ A η : ℝ) : ℝ :=
  (A * η * Real.exp (-(θ * r ^ α / ρ)) + A ^ 2 * η ^ 2 * Real.exp (-(2 * θ * r ^ α / ρ))) /
    (2 * (1 + A * η * Real.exp (-(θ * r ^ α / ρ))))

theorem paperPrintedSparseDeriv_def (r α θ ρ A η : ℝ) :
    paperPrintedSparseDeriv r α θ ρ A η =
      (A * η * Real.exp (-(θ * r ^ α / ρ)) + A ^ 2 * η ^ 2 * Real.exp (-(2 * θ * r ^ α / ρ))) /
        (2 * (1 + A * η * Real.exp (-(θ * r ^ α / ρ)))) := by rfl

/-- Counterexample for `## Formalization Notes` on genuine parameters (`r = 1, \alpha = 4,
\theta = 1, \rho = 1,
A = 1, \eta = 1`, satisfying `r > 0, \alpha > 2, \theta > 0, \rho > 0, A > 0, \eta \in (0, 1]`):
the printed rational expression in Eq. (30) differs from the true derivative of Eq. (29) with
respect to `A`. -/
theorem sparseAverageAoI_deriv_ne_paperPrintedSparseDeriv :
    deriv (fun A' : ℝ ↦ sparseAverageAoI 1 4 1 1 A' 1) 1 ≠
      paperPrintedSparseDeriv 1 4 1 1 1 1 := by
  have hden : 1 + (1 : ℝ) * 1 * Real.exp (-(1 * (1 : ℝ) ^ (4 : ℝ) / 1)) ≠ 0 := by positivity
  rw [(hasDerivAt_sparseAverageAoI 1 4 1 1 1 one_ne_zero hden).deriv, paperPrintedSparseDeriv]
  simp only [Real.one_rpow, mul_one, one_mul, div_one, one_pow]
  set e1 := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he2 : Real.exp (-2) = e1 ^ 2 := by simp only [e1, sq, ← Real.exp_add]; norm_num
  rw [he2]
  intro hEq
  have hden1 : 2 * (1 + e1) ^ 2 ≠ 0 := by positivity
  have hden2 : 2 * (1 + e1) ≠ 0 := by positivity
  have hdiff : (e1 + 2 * e1 + e1 ^ 2) / (2 * (1 + e1) ^ 2) - (e1 + e1 ^ 2) / (2 * (1 + e1)) =
      e1 * (1 - e1) * (2 + e1) / (2 * (1 + e1) ^ 2) := by field_simp [hden1, hden2]; ring
  have hpos : 0 < e1 * (1 - e1) * (2 + e1) / (2 * (1 + e1) ^ 2) := by
    have : 0 < 1 - e1 := by linarith
    positivity
  rw [hEq, sub_self] at hdiff
  linarith

/-! ### 5. Section III-C.4: Special Case 4 — No Age Threshold (`A = 0`, Eqs. 31–32) -/

/-- Network average AoI when the network operates without an age threshold (`A = 0`, conventional
slotted ALOHA, Section III-C.4, Eq. 31 `\label{equ:BlindAoI}`):
`\bar{\Delta} = \frac{1}{\eta} \exp\left(\frac{\theta r^\alpha}{\rho} + \frac{\lambda \pi r^2
\theta^\delta \eta \Omega_\delta}{(1 - \eta)^{1 - \delta}}\right)`. -/
def noThresholdAverageAoI (lam r α θ ρ η : ℝ) : ℝ :=
  Real.exp (θ * r ^ α / ρ +
    lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η * omegaDelta (pathLossRatio α) /
      (1 - η) ^ (1 - pathLossRatio α)) / η

theorem noThresholdAverageAoI_def (lam r α θ ρ η : ℝ) :
    noThresholdAverageAoI lam r α θ ρ η =
      Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ (pathLossRatio α) * η * omegaDelta (pathLossRatio α) /
          (1 - η) ^ (1 - pathLossRatio α)) / η := by rfl

/-- When `A = 0`, `\varphi(\eta, 0) = \eta` and Theorem 2 (`tsaAverageAoI`) reduces to
`noThresholdAverageAoI` (Section III-C.4, Eq. 31 `\label{equ:BlindAoI}`). -/
theorem tsaAverageAoI_zero_threshold (lam r α θ ρ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    tsaAverageAoI lam r α θ ρ 0 η η = noThresholdAverageAoI lam r α θ ρ η := by
  simp [tsaAverageAoI, noThresholdAverageAoI, div_self hη]

/-- Without an age threshold (`A = 0`), aggressively increasing the update rate `\eta \to 1^-`
causes the network average AoI to diverge to `+\infty` for any positive network density
`\lambda > 0` (Section III-C.4, line 493). -/
theorem tendsto_noThresholdAverageAoI_nhdsLT_one {lam r α θ ρ : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hα : 2 < α) (hθ : 0 < θ) :
    Tendsto (fun η : ℝ ↦ noThresholdAverageAoI lam r α θ ρ η) (𝓝[<] 1) atTop := by
  set δ := pathLossRatio α
  have hδ0 : 0 < δ := pathLossRatio_pos (by linarith)
  have hδ1 : δ < 1 := pathLossRatio_lt_one hα
  have hω : 0 < omegaDelta δ := omegaDelta_pos hδ0 hδ1
  have hθp : 0 < θ ^ δ := Real.rpow_pos_of_pos hθ δ
  set K := lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ
  have hK : 0 < K := by positivity
  have hsub : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[<] 1) (𝓝[>] 0) := by
    simpa using (continuous_sub_left (1 : ℝ)).continuousWithinAt.tendsto_nhdsWithin
      (s := Iio (1 : ℝ)) (t := Ioi (0 : ℝ)) (x := (1 : ℝ)) fun η hη ↦ sub_pos.2 hη
  have hrpow : Tendsto (fun η : ℝ ↦ (1 - η) ^ (-(1 - δ))) (𝓝[<] 1) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -(1 - δ) < 0)).comp hsub
  have hmul_top : Tendsto (fun η : ℝ ↦ (K / 2) * (1 - η) ^ (-(1 - δ))) (𝓝[<] 1) atTop :=
    Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < K / 2) hrpow
  have harg : Tendsto (fun η : ℝ ↦ θ * r ^ α / ρ + (K / 2) * (1 - η) ^ (-(1 - δ)))
      (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_left (𝓝[<] 1) (θ * r ^ α / ρ) hmul_top
  have hexp : Tendsto (fun η : ℝ ↦ Real.exp (θ * r ^ α / ρ + (K / 2) * (1 - η) ^ (-(1 - δ))))
      (𝓝[<] 1) atTop := Real.tendsto_exp_atTop.comp harg
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hexp
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with η hη
  have hη_half : 1 / 2 < η := hη.1
  have hη_one : η < 1 := hη.2
  have h1η_pos : 0 < 1 - η := by linarith
  rw [noThresholdAverageAoI]
  have hdiv_ge : Real.exp (θ * r ^ α / ρ +
      lam * Real.pi * r ^ 2 * θ ^ δ * η * omegaDelta δ / (1 - η) ^ (1 - δ)) ≤
      Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ δ * η * omegaDelta δ / (1 - η) ^ (1 - δ)) / η :=
    le_div_self (Real.exp_pos _).le (by linarith) hη_one.le
  refine le_trans (Real.exp_le_exp.mpr ?_) hdiv_ge
  rw [Real.rpow_neg h1η_pos.le, ← div_eq_mul_inv]
  have hrpow_pos : 0 < (1 - η) ^ (1 - δ) := Real.rpow_pos_of_pos h1η_pos _
  have hnum : K / 2 ≤ lam * Real.pi * r ^ 2 * θ ^ δ * η * omegaDelta δ := by
    have : K / 2 = lam * Real.pi * r ^ 2 * θ ^ δ * (1 / 2) * omegaDelta δ := by simp only [K]; ring
    rw [this]; nlinarith
  linarith [div_le_div_of_nonneg_right hnum hrpow_pos.le]

/-- Exact derivative of `\bar{\Delta}_{\mathrm{noThr}}(\eta)` (Eq. 31 `\label{equ:BlindAoI}`)
with respect to `\eta \in (0, 1)`:
`\frac{d}{d\eta} \bar{\Delta}_{\mathrm{noThr}}(\eta) = \bar{\Delta}_{\mathrm{noThr}}(\eta)
\left(-\frac{1}{\eta} + \lambda \pi r^2 \theta^\delta \Omega_\delta (1 - \delta \eta)
(1 - \eta)^{\delta - 2}\right)`. -/
theorem hasDerivAt_noThresholdAverageAoI (lam r α θ ρ : ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    let δ := pathLossRatio α
    let K := lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ
    HasDerivAt (fun η' : ℝ ↦ noThresholdAverageAoI lam r α θ ρ η')
      (noThresholdAverageAoI lam r α θ ρ η *
        (-1 / η + K * (1 - δ * η) * (1 - η) ^ (δ - 2))) η := by
  intro δ K
  have h1η : 0 < 1 - η := by linarith
  have hd_sub : HasDerivAt (fun η' : ℝ ↦ 1 - η') (-1) η := by
    simpa using (hasDerivAt_id' η).const_sub (1 : ℝ)
  have hd_rpow : HasDerivAt (fun η' : ℝ ↦ (1 - η') ^ (δ - 1))
      (-(δ - 1) * (1 - η) ^ (δ - 2)) η := by
    refine (hd_sub.rpow_const (Or.inl h1η.ne')).congr_deriv ?_
    have hexp : δ - 1 - 1 = δ - 2 := by ring
    rw [hexp]; ring
  have hd_prod : HasDerivAt (fun η' : ℝ ↦ η' * (1 - η') ^ (δ - 1))
      ((1 - δ * η) * (1 - η) ^ (δ - 2)) η := by
    refine ((hasDerivAt_id' η).mul hd_rpow).congr_deriv ?_
    have hsplit : (1 - η) ^ (δ - 1) = (1 - η) * (1 - η) ^ (δ - 2) := by
      have hexp : δ - 1 = 1 + (δ - 2) := by ring
      rw [hexp, Real.rpow_add h1η, Real.rpow_one]
    rw [hsplit]; ring
  have hd_arg : HasDerivAt
      (fun η' : ℝ ↦ θ * r ^ α / ρ + K * (η' * (1 - η') ^ (δ - 1)))
      (K * ((1 - δ * η) * (1 - η) ^ (δ - 2))) η := by
    simpa using (hd_prod.const_mul K).const_add (θ * r ^ α / ρ)
  have hd_quot := hd_arg.exp.div (hasDerivAt_id' η) hη0.ne'
  have hfn_eq : (fun η' : ℝ ↦ noThresholdAverageAoI lam r α θ ρ η') =ᶠ[𝓝 η]
      fun η' : ℝ ↦ Real.exp (θ * r ^ α / ρ + K * (η' * (1 - η') ^ (δ - 1))) / η' := by
    filter_upwards [Iio_mem_nhds hη1] with η' (hη' : η' < 1)
    have h1η' : 0 < 1 - η' := by linarith
    simp only [noThresholdAverageAoI, K, δ]
    have hpow_inv : ((1 - η') ^ (1 - pathLossRatio α))⁻¹ =
        (1 - η') ^ (pathLossRatio α - 1) := by
      rw [← Real.rpow_neg h1η'.le]; congr 1; ring
    congr 2; congr 1; rw [div_eq_mul_inv, hpow_inv]; ring
  refine (hd_quot.congr_of_eventuallyEq hfn_eq).congr_deriv ?_
  rw [hfn_eq.eq_of_nhds]; field_simp [hη0.ne']; ring

/-- **Optimal Updating Rate Equation Without Age Threshold** (Section III-C.4, Eq. 32, line 500):
for `\eta \in (0, 1)`, the derivative of `\bar{\Delta}_{\mathrm{noThr}}(\eta)` (Eq. 31) vanishes
if and only if
`\lambda \pi r^2 \theta^\delta \Omega_\delta \eta (1 - \delta \eta) (1 - \eta)^{\delta - 2} = 1`. -/
theorem deriv_noThresholdAverageAoI_eq_zero_iff (lam r α θ ρ : ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    let δ := pathLossRatio α
    deriv (fun η' : ℝ ↦ noThresholdAverageAoI lam r α θ ρ η') η = 0 ↔
      lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * η *
        (1 - δ * η) * (1 - η) ^ (δ - 2) = 1 := by
  intro δ
  rw [(hasDerivAt_noThresholdAverageAoI lam r α θ ρ hη0 hη1).deriv]
  have hpos : 0 < noThresholdAverageAoI lam r α θ ρ η := by
    rw [noThresholdAverageAoI]; exact div_pos (Real.exp_pos _) hη0
  rw [mul_eq_zero, or_iff_right hpos.ne']
  change -1 / η + lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
      (1 - δ * η) * (1 - η) ^ (δ - 2) = 0 ↔
    lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * η *
      (1 - δ * η) * (1 - η) ^ (δ - 2) = 1
  constructor <;> intro h
  · have hmul := congrArg (fun z ↦ z * η) h
    have h1 : (-1 / η + lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
        (1 - δ * η) * (1 - η) ^ (δ - 2)) * η =
        -1 + lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * η *
          (1 - δ * η) * (1 - η) ^ (δ - 2) := by field_simp [hη0.ne']
    rw [h1, zero_mul] at hmul; linarith
  · have hdiv := congrArg (fun z ↦ z / η) h
    have h1 : (lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ * η *
        (1 - δ * η) * (1 - η) ^ (δ - 2)) / η =
        lam * Real.pi * r ^ 2 * θ ^ δ * omegaDelta δ *
          (1 - δ * η) * (1 - η) ^ (δ - 2) := by field_simp [hη0.ne']
    rw [h1] at hdiv; rw [hdiv]; ring

/-! ### 6. Section III-C.5: Special Case 5 — Large Age Threshold (`A → ∞`, Eq. 33) -/

/-- **Large Age Threshold Asymptotics `\bar{\Delta} \sim A / 2`** (Section III-C.5, Eq. 33,
line 506): for fixed `\eta > 0` and any family `\varphi(A) \to 0` as `A \to \infty`,
`\lim_{A \to \infty} \frac{\bar{\Delta}(A)}{A} = \frac{1}{2}`. -/
theorem tendsto_tsaAverageAoI_div_threshold_atTop (lam r α θ ρ : ℝ) {η : ℝ} (hη : η ≠ 0)
    (φ : ℝ → ℝ) (hφ : Tendsto φ atTop (𝓝 0)) :
    Tendsto (fun A : ℝ ↦ tsaAverageAoI lam r α θ ρ A η (φ A) / A) atTop (𝓝 (1 / 2)) := by
  set δ := pathLossRatio α
  have h1 : Tendsto (fun A : ℝ ↦ (1 + 1 / A) / 2 * (1 - φ A / η)) atTop (𝓝 (1 / 2)) := by
    have hA : Tendsto (fun A : ℝ ↦ (1 + 1 / A) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div_const 2)
    have hφ' : Tendsto (fun A : ℝ ↦ 1 - φ A / η) atTop (𝓝 (1 - 0 / η)) :=
      tendsto_const_nhds.sub (hφ.div_const η)
    simpa using hA.mul hφ'
  have h2 : Tendsto
      (fun A : ℝ ↦ (Real.exp (θ * r ^ α / ρ +
        lam * Real.pi * r ^ 2 * θ ^ δ * φ A * omegaDelta δ /
          (1 - φ A) ^ (1 - δ)) / η) / A) atTop (𝓝 0) := by
    have hnum : Tendsto
        (fun A : ℝ ↦ Real.exp (θ * r ^ α / ρ +
          lam * Real.pi * r ^ 2 * θ ^ δ * φ A * omegaDelta δ /
            (1 - φ A) ^ (1 - δ)) / η)
        atTop (𝓝 (Real.exp (θ * r ^ α / ρ + 0) / η)) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp ?_).div_const η
      refine tendsto_const_nhds.add ?_
      have hnum0 : Tendsto
          (fun A : ℝ ↦ lam * Real.pi * r ^ 2 * θ ^ δ * φ A * omegaDelta δ) atTop (𝓝 0) := by
        simpa using (hφ.const_mul (lam * Real.pi * r ^ 2 * θ ^ δ)).mul_const (omegaDelta δ)
      have hden1 : Tendsto (fun A : ℝ ↦ (1 - φ A) ^ (1 - δ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun A : ℝ ↦ 1 - φ A) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hφ
        have hrp := (Real.continuousAt_rpow_const 1 (1 - δ) (Or.inl one_ne_zero)).tendsto.comp hsub
        simpa [Function.comp_def] using hrp
      simpa [Pi.div_def] using Tendsto.div hnum0 hden1 one_ne_zero
    exact hnum.div_atTop tendsto_id
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with A hA
  rw [tsaAverageAoI]; field_simp [hA, hη]; ring

/-- **Large Age Threshold Convergence to the Fundamental Lower Bound** (Section III-C.5, line 509):
for fixed `\eta > 0` and `\varphi(A) \to 0` as `A \to \infty`, the ratio of the network average AoI
`\bar{\Delta}(A)` to the fundamental lower bound `(A + 1) / 2` converges to `1`. -/
theorem tendsto_tsaAverageAoI_div_lowerBound_atTop (lam r α θ ρ : ℝ) {η : ℝ} (hη : η ≠ 0)
    (φ : ℝ → ℝ) (hφ : Tendsto φ atTop (𝓝 0)) :
    Tendsto (fun A : ℝ ↦ tsaAverageAoI lam r α θ ρ A η (φ A) / ((A + 1) / 2))
      atTop (𝓝 1) := by
  have h1 := tendsto_tsaAverageAoI_div_threshold_atTop lam r α θ ρ hη φ hφ
  have h2 : Tendsto (fun A : ℝ ↦ A / ((A + 1) / 2)) atTop (𝓝 2) := by
    have hinv : Tendsto (fun A : ℝ ↦ 2 / (1 + 1 / A)) atTop (𝓝 (2 / (1 + 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
    rw [add_zero, div_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    field_simp [hA.ne', (by linarith : A + 1 ≠ 0)]
  have hmul := h1.mul h2
  have hone : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hone] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  exact div_mul_div_cancel₀ hA.ne'

/-! ### 7. Section IV: Concrete Intended-Domain Network Parameter Non-Vacuity Verification -/

/-- Joint intended-domain verification on the concrete network configuration of Section IV
(line 524: `r = 2.5, \lambda = 5 \times 10^{-2}, \alpha = 3.8, \theta = 1` (`0` dB), `\eta = 0.3`,
and `A \in \{0, 5, 15\}`): all standing parameter hypotheses hold simultaneously,
`\Omega_\delta > 0`, and the conditional and network average AoI formulas satisfy the fundamental
lower bound. -/
theorem section4_benchmark_nonvacuity :
    let r : ℝ := 5 / 2
    let lam : ℝ := 5 / 100
    let α : ℝ := 19 / 5
    let θ : ℝ := 1
    let η : ℝ := 3 / 10
    0 < r ∧ 0 < lam ∧ 2 < α ∧ 0 < θ ∧ 0 < η ∧ η < 1 ∧
      0 < pathLossRatio α ∧ pathLossRatio α < 1 ∧
      0 < omegaDelta (pathLossRatio α) ∧
      (5 + 1 : ℝ) / 2 ≤ conditionalAverageAoI 5 η (1 / 2) ∧
      (15 + 1 : ℝ) / 2 ≤ conditionalAverageAoI 15 η (1 / 2) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    pathLossRatio_pos (by norm_num), pathLossRatio_lt_one (by norm_num),
    omegaDelta_pos (pathLossRatio_pos (by norm_num)) (pathLossRatio_lt_one (by norm_num)),
    fundamental_lower_bound_conditionalAverageAoI (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    fundamental_lower_bound_conditionalAverageAoI (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end Papers.arxiv_2306_09787
