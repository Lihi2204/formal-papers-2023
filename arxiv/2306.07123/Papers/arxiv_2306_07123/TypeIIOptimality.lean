module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Analysis of the Relative Entropy Asymmetry in the Regularization
   of Empirical Risk Minimization", arXiv:2306.07123 (v1), https://arxiv.org/abs/2306.07123v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07123.TypeII

/-!
# Type-II ERM-RER Variational Optimality (Lemmas 2–3 and Theorem 1)

This module formalizes the variational optimality analysis of the Type-II ERM-RER problem from
Section IV of Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor,
*Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization*
(`arXiv:2306.07123v1`), including the Lagrangian functional, its agreement with the Type-II
objective on $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$, its Gateaux directional
derivative and Euler–Lagrange stationarity characterization, unconditional unique optimality on
$\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ (Lemma 2), repaired global optimality on
$\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ and strict suboptimality outside
$\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ (Theorem 1 and Lemma 3), and the
out-of-support low-regularization counterexample.

## Main declarations

* `Papers.arxiv_2306_07123.typeIILagrangian`,
  `Papers.arxiv_2306_07123.typeIILagrangian_toReal_rnDeriv_eq_typeIIObjective`,
  `Papers.arxiv_2306_07123.typeIIGateauxDiff`,
  `Papers.arxiv_2306_07123.hasDerivAt_typeIILagrangian`,
  `Papers.arxiv_2306_07123.typeIIGateauxDiff_typeIIGibbsDensity_eq_zero`,
  `Papers.arxiv_2306_07123.ae_eq_div_of_typeIIGateauxDiff_eq_zero`: the Type-II Lagrangian
  functional $L(g, \beta)$, its exact agreement with the Type-II objective on $\bigcirc_Q$, its
  Gateaux directional derivative $\partial L(g, \beta; h)$, and the Euler–Lagrange stationarity
  characterization (equations (20)–(26)).
* `Papers.arxiv_2306_07123.klDiv_typeIIGibbsMeasure_ne_top_of_integrable_ratio`: automatic
  finiteness of $\mathsf{D}(Q \| \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}})$
  whenever a competitor with finite objective exists.
* `Papers.arxiv_2306_07123.typeIIObjective_typeIIGibbsMeasure_le_of_mem_mutualACDomain`,
  `Papers.arxiv_2306_07123.typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_mutualACDomain`:
  Lemma 2 (unconditional unique optimality of
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ for the ancillary Type-II
  ERM-RER problem on $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$).
* `Papers.arxiv_2306_07123.typeIIObjective_typeIIGibbsMeasure_le_of_mem_typeIIDomain`,
  `Papers.arxiv_2306_07123.typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_typeIIDomain`,
  `Papers.arxiv_2306_07123.typeIIObjective_typeIIGibbsMeasure_lt_of_mem_diff_mutualACDomain`:
  Theorem 1 and Lemma 3 (unique global optimality of
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ over
  $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ and strict suboptimality of every
  $P \in \bigtriangledown_Q \setminus \bigcirc_Q$ whenever
  $\forall \theta \in \mathcal{M},\, 0 \le \bar{K}_{Q,\boldsymbol{z}}(\lambda) +
  \mathsf{L}_{\boldsymbol{z}}(\theta)$).
* `Papers.arxiv_2306_07123.counterexample_Theo_ERMType2RadNikMutualAbs`:
  counterexample to unconditioned Theorem 1 and Lemma 3 when $\inf_{\theta \in \mathcal{M}}
  \mathsf{L}_{\boldsymbol{z}}(\theta) < \delta^\star_{Q,\boldsymbol{z}}$ and
  $\bar{K}_{Q,\boldsymbol{z}}(\lambda) < -\inf_{\theta \in \mathcal{M}}
  \mathsf{L}_{\boldsymbol{z}}(\theta)$.

## Source correspondence

* `\label{lemm_Type2RNDbigcirc}`, `\label{EqKlambInPsolverPf}`: `typeIILagrangian`,
  `typeIILagrangian_toReal_rnDeriv_eq_typeIIObjective`, `typeIIGateauxDiff`,
  `hasDerivAt_typeIILagrangian`, `typeIIGateauxDiff_typeIIGibbsDensity_eq_zero`,
  `ae_eq_div_of_typeIIGateauxDiff_eq_zero`,
  `typeIIObjective_typeIIGibbsMeasure_le_of_mem_mutualACDomain`,
  `typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_mutualACDomain`.
* `\label{Theo_ERMType2RadNikMutualAbs}`, `\label{Eq_ProofT2IneOp2}`:
  `typeIIObjective_typeIIGibbsMeasure_le_of_mem_typeIIDomain`,
  `typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_typeIIDomain`,
  `typeIIObjective_typeIIGibbsMeasure_lt_of_mem_diff_mutualACDomain`,
  `counterexample_Theo_ERMType2RadNikMutualAbs`.

## Formalization Notes

* In Theorem 1 and Lemma 3, `arXiv:2306.07123v1` states that for all
  $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the mutually absolutely continuous measure
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} \in \bigcirc_Q$ minimizes
  $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P)$ over all
  $P \in \bigtriangledown_Q$, even when the ERM minimizer set $\mathcal{T}(\boldsymbol{z})$ lies
  outside the support of $Q$. While
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is unconditionally the unique
  minimizer on $\bigcirc_Q$ (Lemma 2), global optimality over $\bigtriangledown_Q$ requires
  $\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \inf_{\theta \in \mathcal{M}}
  \mathsf{L}_{\boldsymbol{z}}(\theta) \ge 0$ (which holds whenever
  $\bar{K}_{Q,\boldsymbol{z}}(\lambda) \ge 0$ or $\delta^\star_{Q,\boldsymbol{z}} =
  \inf_{\theta \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\theta)$). When
  $\inf_{\theta \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\theta) <
  \delta^\star_{Q,\boldsymbol{z}}$ and $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is small
  enough that $\bar{K}_{Q,\boldsymbol{z}}(\lambda) < -\inf_{\theta \in \mathcal{M}}
  \mathsf{L}_{\boldsymbol{z}}(\theta)$, assigning positive probability mass outside the support of
  $Q$ strictly decreases the Type-II objective below that of
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$
  (`counterexample_Theo_ERMType2RadNikMutualAbs`). See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_07123

section TypeIIOptimality

variable {M X Y : Type*} [MeasurableSpace M]

/-- The Lagrangian functional
$L(g, \beta) = \int \left(\mathsf{L}_{\boldsymbol{z}}(\theta) g(\theta) - \lambda \log g(\theta) +
\beta (g(\theta) - 1)\right)\,\mathrm{d}Q(\theta)$ of equation (22). -/
noncomputable def typeIILagrangian (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (g : M → ℝ) (β : ℝ) : ℝ :=
  ∫ θ, (empiricalRisk f ℓ z θ * g θ - lam * Real.log (g θ) + β * (g θ - 1)) ∂Q

lemma typeIILagrangian_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (g : M → ℝ) (β : ℝ) :
    typeIILagrangian f ℓ z Q lam g β =
      ∫ θ, (empiricalRisk f ℓ z θ * g θ - lam * Real.log (g θ) + β * (g θ - 1)) ∂Q :=
  rfl

/-- **Agreement of the Type-II Lagrangian with the Type-II objective on
$\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$** (equations (20)–(22)): for any
$P \in \bigcirc_Q$ with integrable empirical risk and finite $\mathsf{D}(Q \| P)$, the constraint
term $\beta \int (\frac{\mathrm{d}P}{\mathrm{d}Q} - 1)\,\mathrm{d}Q$ vanishes and
$L(\frac{\mathrm{d}P}{\mathrm{d}Q}, \beta) = \mathsf{R}_{\boldsymbol{z}}(P) +
\lambda \mathsf{D}(Q \| P)$. -/
theorem typeIILagrangian_toReal_rnDeriv_eq_typeIIObjective
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q] {lam : ℝ}
    {P : Measure M} (hP : P ∈ mutualACDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl_P : klDiv Q P ≠ ∞) (β : ℝ) :
    typeIILagrangian f ℓ z Q lam (fun θ ↦ (P.rnDeriv Q θ).toReal) β =
      typeIIObjective f ℓ z Q lam P := by
  have hP_prob : IsProbabilityMeasure P := (mem_mutualACDomain_iff.1 hP).1
  have hQP : Q ≪ P := (mem_mutualACDomain_iff.1 hP).2.1
  have hPQ : P ≪ Q := (mem_mutualACDomain_iff.1 hP).2.2
  have hInt_L : Integrable (fun θ ↦ empiricalRisk f ℓ z θ * (P.rnDeriv Q θ).toReal) Q := by
    have h := (integrable_toReal_rnDeriv_mul_iff hPQ).2 hintL
    exact h.congr (ae_of_all Q fun θ ↦ mul_comm _ _)
  have hInt_llr : Integrable (llr Q P) Q := (klDiv_ne_top_iff.1 hkl_P).2
  have h_llr_eq : (fun θ ↦ -Real.log (P.rnDeriv Q θ).toReal) =ᵐ[Q] llr Q P := by
    filter_upwards [neg_llr hQP] with θ hneg
    have hneg' : llr Q P θ = -llr P Q θ := neg_eq_iff_eq_neg.1 hneg
    simp [hneg', llr_def]
  have hInt_log : Integrable (fun θ ↦ Real.log (P.rnDeriv Q θ).toReal) Q := by
    have hneg_int : Integrable (fun θ ↦ -Real.log (P.rnDeriv Q θ).toReal) Q :=
      hInt_llr.congr h_llr_eq.symm
    simpa using hneg_int.neg
  have hInt_rn : Integrable (fun θ ↦ (P.rnDeriv Q θ).toReal - 1) Q :=
    Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)
  have h_int_L : ∫ θ, empiricalRisk f ℓ z θ * (P.rnDeriv Q θ).toReal ∂Q =
      expectedEmpiricalRisk f ℓ z P := by
    have hcomm : (fun θ ↦ empiricalRisk f ℓ z θ * (P.rnDeriv Q θ).toReal) =
        fun θ ↦ (P.rnDeriv Q θ).toReal * empiricalRisk f ℓ z θ := by
      ext θ; ring
    rw [hcomm, integral_toReal_rnDeriv_mul hPQ, expectedEmpiricalRisk_def]
  have h_int_log : ∫ θ, Real.log (P.rnDeriv Q θ).toReal ∂Q = -(klDiv Q P).toReal := by
    rw [toReal_klDiv_of_measure_eq hQP (by simp), ← integral_congr_ae h_llr_eq, integral_neg,
      neg_neg]
  have h_int_rn : ∫ θ, ((P.rnDeriv Q θ).toReal - 1) ∂Q = 0 := by
    rw [integral_sub Measure.integrable_toReal_rnDeriv (integrable_const 1),
      Measure.integral_toReal_rnDeriv hPQ, integral_const, probReal_univ, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hInt_sub : Integrable (fun θ ↦ empiricalRisk f ℓ z θ * (P.rnDeriv Q θ).toReal -
      lam * Real.log (P.rnDeriv Q θ).toReal) Q :=
    hInt_L.sub (hInt_log.const_mul lam)
  have hInt_beta : Integrable (fun θ ↦ β * ((P.rnDeriv Q θ).toReal - 1)) Q :=
    hInt_rn.const_mul β
  rw [typeIILagrangian_def,
    integral_add hInt_sub hInt_beta,
    integral_sub hInt_L (hInt_log.const_mul lam),
    integral_const_mul, integral_const_mul,
    h_int_L, h_int_log, h_int_rn, typeIIObjective_def]
  ring

/-- The Gateaux differential
$\partial L(g, \beta; h) = \int h(\theta)\left(\mathsf{L}_{\boldsymbol{z}}(\theta) + \beta -
\lambda (g(\theta))^{-1}\right)\,\mathrm{d}Q(\theta)$ of the Lagrangian $L$ in the direction $h$
(equation (23)). -/
noncomputable def typeIIGateauxDiff (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (g : M → ℝ) (β : ℝ) (h : M → ℝ) : ℝ :=
  ∫ θ, h θ * (empiricalRisk f ℓ z θ + β - lam * (g θ)⁻¹) ∂Q

lemma typeIIGateauxDiff_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (g : M → ℝ) (β : ℝ) (h : M → ℝ) :
    typeIIGateauxDiff f ℓ z Q lam g β h =
      ∫ θ, h θ * (empiricalRisk f ℓ z θ + β - lam * (g θ)⁻¹) ∂Q :=
  rfl

/-- **Gateaux differentiability of the Type-II Lagrangian** (equation (23)): for any $Q$-a.e.
positive density $g$ with finite Lagrangian and any $g$-dominated measurable direction $h$
($|h(\theta)| \le C g(\theta)$ $Q$-a.e.), the directional derivative
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0} L(g + \varepsilon h,
\beta)$ exists and equals `typeIIGateauxDiff f ℓ z Q lam g β h`. -/
theorem hasDerivAt_typeIILagrangian {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam β : ℝ} {g h : M → ℝ}
    (hg_meas : AEMeasurable g Q) (hh_meas : AEMeasurable h Q)
    (hg_pos : ∀ᵐ θ ∂Q, 0 < g θ)
    (hInt_gL : Integrable (fun θ ↦ empiricalRisk f ℓ z θ * g θ) Q)
    (hInt_log : Integrable (fun θ ↦ Real.log (g θ)) Q)
    (hInt_g : Integrable g Q)
    (hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂Q, |h θ| ≤ C * g θ) :
    HasDerivAt (fun ε : ℝ ↦ typeIILagrangian f ℓ z Q lam (fun θ ↦ g θ + ε * h θ) β)
      (typeIIGateauxDiff f ℓ z Q lam g β h) 0 := by
  obtain ⟨C, hC_nonneg, hC⟩ := hdom
  set δ : ℝ := (2 * (C + 1))⁻¹
  have hδ_pos : 0 < δ := inv_pos.2 (by linarith)
  let bound : M → ℝ := fun θ ↦
    C * (empiricalRisk f ℓ z θ * g θ) + (|β| * C) * g θ + 2 * |lam| * C
  have hInt_bound : Integrable bound Q :=
    ((hInt_gL.const_mul C).add (hInt_g.const_mul (|β| * C))).add (integrable_const _)
  have hInt_F0 : Integrable
      (fun θ ↦ empiricalRisk f ℓ z θ * (g θ + (0 : ℝ) * h θ) -
        lam * Real.log (g θ + (0 : ℝ) * h θ) + β * (g θ + (0 : ℝ) * h θ - 1)) Q := by
    have h1 : Integrable (fun θ ↦ empiricalRisk f ℓ z θ * g θ - lam * Real.log (g θ)) Q :=
      hInt_gL.sub (hInt_log.const_mul lam)
    have h2 : Integrable (fun θ ↦ β * (g θ - 1)) Q :=
      (hInt_g.sub (integrable_const 1)).const_mul β
    have h3 : Integrable (fun θ ↦ empiricalRisk f ℓ z θ * g θ - lam * Real.log (g θ) +
        β * (g θ - 1)) Q := h1.add h2
    simpa only [zero_mul, add_zero] using h3
  have hF_meas : ∀ ε : ℝ, AEMeasurable
      (fun θ ↦ empiricalRisk f ℓ z θ * (g θ + ε * h θ) -
        lam * Real.log (g θ + ε * h θ) + β * (g θ + ε * h θ - 1)) Q := fun ε ↦ by
    have hgh : AEMeasurable (fun θ ↦ g θ + ε * h θ) Q := hg_meas.add (hh_meas.const_mul ε)
    exact ((hmeas.mul hgh).sub ((Real.measurable_log.comp_aemeasurable hgh).const_mul lam)).add
      ((hgh.sub aemeasurable_const).const_mul β)
  have hF'_meas : AEMeasurable
      (fun θ ↦ h θ * (empiricalRisk f ℓ z θ + β - lam * (g θ + (0 : ℝ) * h θ)⁻¹)) Q := by
    have hgh : AEMeasurable (fun θ ↦ g θ + (0 : ℝ) * h θ) Q := hg_meas.add (hh_meas.const_mul 0)
    exact hh_meas.mul ((hmeas.add aemeasurable_const).sub (hgh.inv.const_mul lam))
  have h_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ε θ ↦ empiricalRisk f ℓ z θ * (g θ + ε * h θ) -
      lam * Real.log (g θ + ε * h θ) + β * (g θ + ε * h θ - 1))
    (F' := fun ε θ ↦ h θ * (empiricalRisk f ℓ z θ + β - lam * (g θ + ε * h θ)⁻¹))
    (bound := bound) (s := Metric.ball (0 : ℝ) δ)
    (Metric.ball_mem_nhds 0 hδ_pos)
    (Eventually.of_forall fun ε ↦ (hF_meas ε).aestronglyMeasurable)
    hInt_F0
    hF'_meas.aestronglyMeasurable
    ?_ hInt_bound ?_).2
  · simpa only [typeIILagrangian_def, typeIIGateauxDiff_def, zero_mul, add_zero] using h_deriv
  · filter_upwards [hg_pos, hC] with θ hθ_pos hθ_C ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have h_abs_eps_h : |ε * h θ| ≤ (1 / 2) * g θ := by
      rw [abs_mul]
      have h1 : |ε| * |h θ| ≤ δ * (C * g θ) :=
        mul_le_mul hε.le hθ_C (abs_nonneg _) hδ_pos.le
      have h2 : δ * C ≤ 1 / 2 := by
        dsimp [δ]
        rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1)) two_pos]
        linarith
      calc |ε| * |h θ|
        _ ≤ (δ * C) * g θ := by linarith
        _ ≤ (1 / 2) * g θ := mul_le_mul_of_nonneg_right h2 hθ_pos.le
    have h_ge : (1 / 2) * g θ ≤ g θ + ε * h θ := by
      linarith [(abs_le.1 h_abs_eps_h).1]
    have h_pos_pert : 0 < g θ + ε * h θ := by linarith
    have hL_nonneg : 0 ≤ empiricalRisk f ℓ z θ := empiricalRisk_nonneg hℓ z θ
    have h_tri : |empiricalRisk f ℓ z θ + β - lam * (g θ + ε * h θ)⁻¹| ≤
        empiricalRisk f ℓ z θ + |β| + |lam| * (g θ + ε * h θ)⁻¹ := by
      have h1 : |empiricalRisk f ℓ z θ + β - lam * (g θ + ε * h θ)⁻¹| ≤
          |empiricalRisk f ℓ z θ + β| + |lam * (g θ + ε * h θ)⁻¹| := abs_sub _ _
      have h2 : |empiricalRisk f ℓ z θ + β| ≤ empiricalRisk f ℓ z θ + |β| := by
        calc |empiricalRisk f ℓ z θ + β|
          _ ≤ |empiricalRisk f ℓ z θ| + |β| := abs_add_le _ _
          _ = empiricalRisk f ℓ z θ + |β| := by rw [abs_of_nonneg hL_nonneg]
      have h3 : |lam * (g θ + ε * h θ)⁻¹| = |lam| * (g θ + ε * h θ)⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.2 h_pos_pert)]
      linarith
    have h_inv_le : (g θ + ε * h θ)⁻¹ ≤ 2 * (g θ)⁻¹ := by
      have h := inv_anti₀ (by linarith : (0 : ℝ) < (1 / 2) * g θ) h_ge
      simpa [mul_inv, inv_div, mul_comm] using h
    rw [Real.norm_eq_abs, abs_mul]
    calc |h θ| * |empiricalRisk f ℓ z θ + β - lam * (g θ + ε * h θ)⁻¹|
      _ ≤ |h θ| * (empiricalRisk f ℓ z θ + |β| + |lam| * (g θ + ε * h θ)⁻¹) :=
          mul_le_mul_of_nonneg_left h_tri (abs_nonneg _)
      _ ≤ (C * g θ) * (empiricalRisk f ℓ z θ + |β| + |lam| * (2 * (g θ)⁻¹)) := by
          refine mul_le_mul hθ_C ?_ (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left h_inv_le (abs_nonneg lam)
          linarith
      _ = bound θ := by
          dsimp [bound]
          have hg_ne : g θ ≠ 0 := hθ_pos.ne'
          field_simp [hg_ne]
  · filter_upwards [hg_pos, hC] with θ hθ_pos hθ_C ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have h_abs_eps_h : |ε * h θ| ≤ (1 / 2) * g θ := by
      rw [abs_mul]
      have h1 : |ε| * |h θ| ≤ δ * (C * g θ) :=
        mul_le_mul hε.le hθ_C (abs_nonneg _) hδ_pos.le
      have h2 : δ * C ≤ 1 / 2 := by
        dsimp [δ]
        rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1)) two_pos]
        linarith
      calc |ε| * |h θ|
        _ ≤ (δ * C) * g θ := by linarith
        _ ≤ (1 / 2) * g θ := mul_le_mul_of_nonneg_right h2 hθ_pos.le
    have h_pos_pert : 0 < g θ + ε * h θ := by
      linarith [(abs_le.1 h_abs_eps_h).1]
    have h_lin : HasDerivAt (fun x : ℝ ↦ g θ + x * h θ) (h θ) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (h θ)).const_add (g θ)
    have h1 : HasDerivAt (fun x : ℝ ↦ empiricalRisk f ℓ z θ * (g θ + x * h θ))
        (empiricalRisk f ℓ z θ * h θ) ε := h_lin.const_mul (empiricalRisk f ℓ z θ)
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * Real.log (g θ + x * h θ))
        (lam * (h θ / (g θ + ε * h θ))) ε :=
      (h_lin.log h_pos_pert.ne').const_mul lam
    have h3 : HasDerivAt (fun x : ℝ ↦ β * (g θ + x * h θ - 1)) (β * h θ) ε :=
      (h_lin.sub_const 1).const_mul β
    convert (h1.sub h2).add h3 using 1
    ring

/-- **Pointwise stationarity equation for the Type-II density** (equation (25)): for
$\lambda \ne 0$, the Type-II density $g(\theta) = \frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda)
+ \mathsf{L}_{\boldsymbol{z}}(\theta)}$ satisfies
$\mathsf{L}_{\boldsymbol{z}}(\theta) + \bar{K}_{Q,\boldsymbol{z}}(\lambda) -
\lambda (g(\theta))^{-1} = 0$ for all $\theta \in \mathcal{M}$. -/
theorem empiricalRisk_add_typeIIKFunction_sub_inv_typeIIGibbsDensity (f : M → X → Y)
    (ℓ : Y → Y → ℝ) {n : ℕ} (z : Fin n → X × Y) (Q : Measure M)
    {lam : ℝ} (hlam : lam ≠ 0) (θ : M) :
    empiricalRisk f ℓ z θ + typeIIKFunction f ℓ z Q lam -
      lam * (typeIIGibbsDensity f ℓ z Q lam θ)⁻¹ = 0 := by
  rw [typeIIGibbsDensity_def, inv_div, mul_div_cancel₀ _ hlam]
  ring

/-- **Vanishing of the Gateaux differential at the Type-II density** (equations (24)–(26)): for
$\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ and every direction $h : \mathcal{M} \to
\mathbb{R}$,
$\partial L\left(\frac{\mathrm{d}\bar{P}}{\mathrm{d}Q}, \bar{K}_{Q,\boldsymbol{z}}(\lambda);
h\right) = 0$. -/
theorem typeIIGateauxDiff_typeIIGibbsDensity_eq_zero (f : M → X → Y) (ℓ : Y → Y → ℝ)
    {n : ℕ} (z : Fin n → X × Y) (Q : Measure M) {lam : ℝ}
    (hlam : lam ∈ typeIIKSet f ℓ z Q) (h : M → ℝ) :
    typeIIGateauxDiff f ℓ z Q lam (typeIIGibbsDensity f ℓ z Q lam)
      (typeIIKFunction f ℓ z Q lam) h = 0 := by
  rw [typeIIGateauxDiff_def]
  simp [empiricalRisk_add_typeIIKFunction_sub_inv_typeIIGibbsDensity f ℓ z Q hlam.1.ne']

/-- **Euler–Lagrange stationarity characterization of the Type-II density** (equations (24)–(26)):
if a $Q$-a.e. positive density $g$ has integrable Euler–Lagrange residual
$\mathsf{L}_{\boldsymbol{z}} + \beta - \lambda g^{-1}$ and satisfies $\partial L(g, \beta; h) = 0$
for all measurable nonnegative directions $h : \mathcal{M} \to [0, 1]$, then
$g(\theta) = \frac{\lambda}{\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)}$ $Q$-almost everywhere. -/
theorem ae_eq_div_of_typeIIGateauxDiff_eq_zero
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} {lam β : ℝ} (hlam : lam ≠ 0) {g : M → ℝ}
    (hg_pos : ∀ᵐ θ ∂Q, 0 < g θ)
    (hInt : Integrable (fun θ ↦ empiricalRisk f ℓ z θ + β - lam * (g θ)⁻¹) Q)
    (hstat : ∀ h : M → ℝ, Measurable h → (∀ θ, 0 ≤ h θ) → (∀ θ, h θ ≤ 1) →
      typeIIGateauxDiff f ℓ z Q lam g β h = 0) :
    g =ᵐ[Q] fun θ ↦ lam / (β + empiricalRisk f ℓ z θ) := by
  let φ : M → ℝ := fun θ ↦ empiricalRisk f ℓ z θ + β - lam * (g θ)⁻¹
  have hset_zero : ∀ s : Set M, MeasurableSet s → ∫ θ in s, φ θ ∂Q = 0 := by
    intro s hs
    have h0 := hstat (s.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hs)
      (fun θ ↦ by by_cases hθ : θ ∈ s <;> simp [hθ])
      (fun θ ↦ by by_cases hθ : θ ∈ s <;> simp [hθ])
    rw [typeIIGateauxDiff_def] at h0
    have hind : (fun θ ↦ s.indicator (fun _ ↦ (1 : ℝ)) θ * φ θ) = s.indicator φ := by
      ext θ
      by_cases hθ : θ ∈ s <;> simp [hθ]
    rw [hind, integral_indicator hs] at h0
    exact h0
  have hφ_zero : φ =ᵐ[Q] 0 := by
    have h1 : ∀ᵐ θ ∂Q, 0 ≤ φ θ :=
      ae_nonneg_of_forall_setIntegral_nonneg hInt fun s hs _ ↦ (hset_zero s hs).ge
    have h2 : ∀ᵐ θ ∂Q, 0 ≤ -φ θ :=
      ae_nonneg_of_forall_setIntegral_nonneg hInt.neg fun s hs _ ↦ by
        rw [integral_neg, hset_zero s hs, neg_zero]
    filter_upwards [h1, h2] with θ hθ1 hθ2
    change φ θ = 0
    exact le_antisymm (by linarith) hθ1
  filter_upwards [hg_pos, hφ_zero] with θ hpos h0
  dsimp [φ] at h0
  have hEq : β + empiricalRisk f ℓ z θ = lam * (g θ)⁻¹ := by linarith
  have hden_ne : β + empiricalRisk f ℓ z θ ≠ 0 := by
    rw [hEq]
    exact mul_ne_zero hlam (inv_ne_zero hpos.ne')
  rw [eq_div_iff hden_ne, hEq, mul_comm (g θ), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the log-likelihood ratio
$\mathrm{llr}(Q, \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}})$ equals
$-\log\left(\frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)}\right)$ $Q$-almost everywhere. -/
theorem llr_typeIIGibbsMeasure_left_ae_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    llr Q (typeIIGibbsMeasure f ℓ z Q lam) =ᵐ[Q]
      fun θ ↦ -Real.log (typeIIGibbsDensity f ℓ z Q lam θ) := by
  have : IsProbabilityMeasure (typeIIGibbsMeasure f ℓ z Q lam) :=
    isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam
  have hQ_ac : Q ≪ typeIIGibbsMeasure f ℓ z Q lam :=
    absolutelyContinuous_typeIIGibbsMeasure hmeas hℓ hlam
  filter_upwards [neg_llr hQ_ac,
    toReal_rnDeriv_typeIIGibbsMeasure_ae_eq hmeas hℓ hlam] with θ hneg hrn
  have hneg' : llr Q (typeIIGibbsMeasure f ℓ z Q lam) θ =
      -llr (typeIIGibbsMeasure f ℓ z Q lam) Q θ :=
    neg_eq_iff_eq_neg.1 hneg
  simp [hneg', llr_def, hrn]

/-- **Automatic finiteness of
$\mathsf{D}(Q \| \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}})$**:
whenever any competitor $P \in \bigtriangledown_Q$ has $\mathsf{D}(Q \| P) < \infty$ and
$Q$-integrable density ratio $(P.\mathrm{rnDeriv}\,Q\,\theta).\mathrm{toReal} / g(\theta)$, the
pointwise two-sided bound
$\log\frac{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \delta^\star_{Q,\boldsymbol{z}}}{\lambda} \le
\mathrm{llr}(Q, \bar{P})(\theta) \le \mathrm{llr}(Q, P)(\theta) + \frac{u(\theta)}{g(\theta)} - 1$
forces $\mathsf{D}(Q \| \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}) <
\infty$. -/
theorem klDiv_typeIIGibbsMeasure_ne_top_of_integrable_ratio
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIIDomain Q) (hkl_P : klDiv Q P ≠ ∞)
    (hint_ratio : Integrable
      (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) Q) :
    klDiv Q (typeIIGibbsMeasure f ℓ z Q lam) ≠ ∞ := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hQP : Q ≪ P := hP.2
  have hQPbar : Q ≪ typeIIGibbsMeasure f ℓ z Q lam :=
    absolutelyContinuous_typeIIGibbsMeasure hmeas hℓ hlam
  have hInt_llrP : Integrable (llr Q P) Q := (klDiv_ne_top_iff.1 hkl_P).2
  set g : M → ℝ := typeIIGibbsDensity f ℓ z Q lam
  set u : M → ℝ := fun θ ↦ (P.rnDeriv Q θ).toReal
  set M₀ : ℝ := lam / (typeIIKFunction f ℓ z Q lam + deltaStar f ℓ z Q)
  have hu_pos : ∀ᵐ θ ∂Q, 0 < u θ := by
    filter_upwards [Measure.rnDeriv_pos' hQP, Measure.rnDeriv_lt_top P Q] with θ hpos hlt
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hg_meas : AEMeasurable g Q :=
    (integrable_typeIIGibbsDensity hmeas hℓ hlam).aemeasurable
  have hInt_neg_log : Integrable (fun θ ↦ -Real.log (g θ)) Q := by
    let B : M → ℝ := fun θ ↦
      |Real.log M₀| + (|llr Q P θ| + |u θ / g θ - 1|)
    have hInt_B : Integrable B Q :=
      (integrable_const _).add (hInt_llrP.norm.add (hint_ratio.sub (integrable_const 1)).norm)
    refine hInt_B.mono' (Real.measurable_log.comp_aemeasurable hg_meas).neg.aestronglyMeasurable ?_
    filter_upwards [ae_typeIIGibbsDensity_pos_and_le hℓ hlam, hu_pos, neg_llr hQP]
      with θ ⟨hg_pos, hg_le⟩ hu hneg
    have hllrP : llr Q P θ = -Real.log (u θ) := by
      simp [neg_eq_iff_eq_neg.1 hneg, llr_def, u]
    have hlower : -Real.log M₀ ≤ -Real.log (g θ) :=
      neg_le_neg (Real.log_le_log hg_pos hg_le)
    have hupper : -Real.log (g θ) ≤ llr Q P θ + (u θ / g θ - 1) := by
      have hlog_le : Real.log (u θ / g θ) ≤ u θ / g θ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu hg_pos)
      rw [Real.log_div hu.ne' hg_pos.ne'] at hlog_le
      linarith
    rw [Real.norm_eq_abs, abs_le]
    dsimp [B]
    have h1 : -|Real.log M₀| ≤ -Real.log M₀ := neg_le_neg (le_abs_self _)
    have h2 : llr Q P θ ≤ |llr Q P θ| := le_abs_self _
    have h3 : u θ / g θ - 1 ≤ |u θ / g θ - 1| := le_abs_self _
    have h4 : 0 ≤ |Real.log M₀| := abs_nonneg _
    have h5 : 0 ≤ |llr Q P θ| := abs_nonneg _
    have h6 : 0 ≤ |u θ / g θ - 1| := abs_nonneg _
    constructor <;> linarith
  have hInt_llrBar : Integrable (llr Q (typeIIGibbsMeasure f ℓ z Q lam)) Q :=
    hInt_neg_log.congr (llr_typeIIGibbsMeasure_left_ae_eq hmeas hℓ hlam).symm
  exact klDiv_ne_top hQPbar hInt_llrBar

/-- Elementary strict convexity inequality for $-\log$: for $u > 0$ and $g > 0$,
$0 \le \frac{u}{g} - 1 - \log\left(\frac{u}{g}\right)$, with equality if and only if $u = g$. -/
private lemma div_sub_one_sub_log_div_nonneg {u g : ℝ} (hu : 0 < u) (hg : 0 < g) :
    0 ≤ u / g - 1 - Real.log (u / g) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hg)
  linarith

private lemma div_sub_one_sub_log_div_eq_zero_iff {u g : ℝ} (hu : 0 < u) (hg : 0 < g) :
    u / g - 1 - Real.log (u / g) = 0 ↔ u = g := by
  have hpos : 0 < u / g := div_pos hu hg
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, hg.ne']⟩
  have h_eq : u / g - 1 = Real.log (u / g) := sub_eq_zero.1 h
  have h1 : u / g = 1 := by
    by_contra hne
    have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [sub_add_cancel, h_eq, Real.exp_log hpos] at hexp
    exact lt_irrefl _ hexp
  exact (div_eq_one_iff_eq hg.ne').1 h1

/-- If two finite measures satisfy $\mu \le \nu$ and $\mu(\mathcal{M}) = \nu(\mathcal{M})$, then
$\mu = \nu$. -/
private lemma measure_eq_of_le_of_univ_eq {μ ν : Measure M} [IsFiniteMeasure ν]
    (hle : μ ≤ ν) (huniv : μ univ = ν univ) : μ = ν := by
  ext s hs
  have h_le_s : μ s ≤ ν s := hle s
  have h_le_compl : μ sᶜ ≤ ν sᶜ := hle sᶜ
  have h_add_μ : μ s + μ sᶜ = μ univ := measure_add_measure_compl hs
  have h_add_ν : ν s + ν sᶜ = ν univ := measure_add_measure_compl hs
  have h_fin_s : ν s ≠ ∞ := measure_ne_top ν s
  have h_fin_c : ν sᶜ ≠ ∞ := measure_ne_top ν sᶜ
  have h_toReal_μ : (μ s).toReal + (μ sᶜ).toReal = (μ univ).toReal := by
    rw [← ENNReal.toReal_add (h_le_s.trans_lt h_fin_s.lt_top).ne
      (h_le_compl.trans_lt h_fin_c.lt_top).ne, h_add_μ]
  have h_toReal_ν : (ν s).toReal + (ν sᶜ).toReal = (ν univ).toReal := by
    rw [← ENNReal.toReal_add h_fin_s h_fin_c, h_add_ν]
  have h1 : (μ s).toReal ≤ (ν s).toReal :=
    ENNReal.toReal_mono h_fin_s h_le_s
  have h2 : (μ sᶜ).toReal ≤ (ν sᶜ).toReal :=
    ENNReal.toReal_mono h_fin_c h_le_compl
  have h_eq_toReal : (μ s).toReal = (ν s).toReal := by
    rw [huniv] at h_toReal_μ
    linarith
  exact (ENNReal.toReal_eq_toReal_iff'
    (h_le_s.trans_lt h_fin_s.lt_top).ne h_fin_s).1 h_eq_toReal

/-- Core comparison lemma for the Type-II ERM-RER objective: if $P \in \bigtriangledown_Q$ satisfies
the integrated density bound
$\int \frac{(P.\mathrm{rnDeriv}\,Q\,\theta).\mathrm{toReal}}{g(\theta)}\,\mathrm{d}Q(\theta) \le
1 + \frac{\mathsf{R}_{\boldsymbol{z}}(P) - \mathsf{R}_{\boldsymbol{z}}(\bar{P})}{\lambda}$ (which
holds with equality on $\bigcirc_Q$ and holds on all of $\bigtriangledown_Q$ whenever
$\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta) \ge 0$ everywhere), then
$\mathsf{R}_{\boldsymbol{z}}(\bar{P}) + \lambda \mathsf{D}(Q \| \bar{P}) \le
\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P)$, with equality if and only if
$P = \bar{P}$. -/
private lemma typeIIObjective_comparison_core {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ typeIIDomain Q) (hkl_P : klDiv Q P ≠ ∞)
    (hint_ratio : Integrable
      (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) Q)
    (hratio_le : ∫ θ, (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ ∂Q ≤
      1 + (expectedEmpiricalRisk f ℓ z P -
        expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam)) / lam) :
    typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ≤
      typeIIObjective f ℓ z Q lam P ∧
      (typeIIObjective f ℓ z Q lam P =
        typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ↔
          P = typeIIGibbsMeasure f ℓ z Q lam) := by
  have hkl_bar : klDiv Q (typeIIGibbsMeasure f ℓ z Q lam) ≠ ∞ :=
    klDiv_typeIIGibbsMeasure_ne_top_of_integrable_ratio hmeas hℓ hlam hP hkl_P hint_ratio
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hQP : Q ≪ P := hP.2
  set Pbar := typeIIGibbsMeasure f ℓ z Q lam
  have hPbar_prob : IsProbabilityMeasure Pbar :=
    isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam
  have hQPbar : Q ≪ Pbar := absolutelyContinuous_typeIIGibbsMeasure hmeas hℓ hlam
  have hInt_llrP : Integrable (llr Q P) Q := (klDiv_ne_top_iff.1 hkl_P).2
  have hInt_llrBar : Integrable (llr Q Pbar) Q := (klDiv_ne_top_iff.1 hkl_bar).2
  let u : M → ℝ := fun θ ↦ (P.rnDeriv Q θ).toReal
  let g : M → ℝ := typeIIGibbsDensity f ℓ z Q lam
  have hu_pos : ∀ᵐ θ ∂Q, 0 < u θ := by
    filter_upwards [Measure.rnDeriv_pos' hQP, Measure.rnDeriv_lt_top P Q] with θ hpos hlt
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hg_pos : ∀ᵐ θ ∂Q, 0 < g θ := ae_typeIIGibbsDensity_pos hℓ hlam
  have hllr_diff : (fun θ ↦ llr Q P θ - llr Q Pbar θ) =ᵐ[Q]
      fun θ ↦ -Real.log (u θ / g θ) := by
    filter_upwards [neg_llr hQP, llr_typeIIGibbsMeasure_left_ae_eq hmeas hℓ hlam,
      hu_pos, hg_pos] with θ h1 h2 hu hg
    have h1' : llr Q P θ = -Real.log (u θ) := by
      simp [neg_eq_iff_eq_neg.1 h1, llr_def, u]
    rw [h1', h2, Real.log_div hu.ne' hg.ne']
    ring
  have hInt_neg_log : Integrable (fun θ ↦ -Real.log (u θ / g θ)) Q :=
    (hInt_llrP.sub hInt_llrBar).congr hllr_diff
  have hInt_log : Integrable (fun θ ↦ Real.log (u θ / g θ)) Q := by
    simpa using hInt_neg_log.neg
  have hkl_diff : (klDiv Q P).toReal - (klDiv Q Pbar).toReal =
      ∫ θ, -Real.log (u θ / g θ) ∂Q := by
    rw [toReal_klDiv_of_measure_eq hQP (by simp),
      toReal_klDiv_of_measure_eq hQPbar (by simp),
      ← integral_sub hInt_llrP hInt_llrBar]
    exact integral_congr_ae hllr_diff
  have hInt_div_sub_one : Integrable (fun θ ↦ u θ / g θ - 1) Q :=
    hint_ratio.sub (integrable_const 1)
  have h_int_div_sub_one : ∫ θ, (u θ / g θ - 1) ∂Q =
      (∫ θ, u θ / g θ ∂Q) - 1 := by
    rw [integral_sub hint_ratio (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hInt_gap : Integrable (fun θ ↦ u θ / g θ - 1 - Real.log (u θ / g θ)) Q :=
    hInt_div_sub_one.sub hInt_log
  have h_gap_nonneg_ae : ∀ᵐ θ ∂Q, 0 ≤ u θ / g θ - 1 - Real.log (u θ / g θ) := by
    filter_upwards [hu_pos, hg_pos] with θ hu hg
    exact div_sub_one_sub_log_div_nonneg hu hg
  have h_int_gap_nonneg : 0 ≤ ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q :=
    integral_nonneg_of_ae h_gap_nonneg_ae
  have h_int_gap_eq : ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q =
      (∫ θ, u θ / g θ ∂Q) - 1 + ((klDiv Q P).toReal - (klDiv Q Pbar).toReal) := by
    have h_split : (fun θ ↦ u θ / g θ - 1 - Real.log (u θ / g θ)) =
        fun θ ↦ (u θ / g θ - 1) + (-Real.log (u θ / g θ)) := by
      ext θ; ring
    rw [h_split, integral_add hInt_div_sub_one hInt_neg_log, h_int_div_sub_one, hkl_diff]
  have hlam_pos : 0 < lam := hlam.1
  have h_obj_diff : lam * ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q ≤
      typeIIObjective f ℓ z Q lam P - typeIIObjective f ℓ z Q lam Pbar := by
    rw [h_int_gap_eq, typeIIObjective_def, typeIIObjective_def]
    have h_mul := mul_le_mul_of_nonneg_left hratio_le hlam_pos.le
    have h_cancel : lam * (1 + (expectedEmpiricalRisk f ℓ z P -
        expectedEmpiricalRisk f ℓ z Pbar) / lam) =
        lam + (expectedEmpiricalRisk f ℓ z P - expectedEmpiricalRisk f ℓ z Pbar) := by
      field_simp [hlam_pos.ne']
    rw [h_cancel] at h_mul
    linarith
  have h_le : typeIIObjective f ℓ z Q lam Pbar ≤ typeIIObjective f ℓ z Q lam P := by
    have : 0 ≤ lam * ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q :=
      mul_nonneg hlam_pos.le h_int_gap_nonneg
    linarith
  refine ⟨h_le, ⟨fun h_eq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩⟩
  have h_gap_zero : ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q = 0 := by
    have h_le_zero : lam * ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q ≤ 0 := by
      linarith
    have h_nonneg : 0 ≤ lam * ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q :=
      mul_nonneg hlam_pos.le h_int_gap_nonneg
    have h_mul_zero : lam * ∫ θ, (u θ / g θ - 1 - Real.log (u θ / g θ)) ∂Q = 0 :=
      le_antisymm h_le_zero h_nonneg
    exact (mul_eq_zero.1 h_mul_zero).resolve_left hlam_pos.ne'
  have h_ae_zero : ∀ᵐ θ ∂Q, u θ / g θ - 1 - Real.log (u θ / g θ) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_gap_nonneg_ae hInt_gap).1 h_gap_zero
  have h_rn_eq : P.rnDeriv Q =ᵐ[Q] fun θ ↦ ENNReal.ofReal (g θ) := by
    filter_upwards [h_ae_zero, hu_pos, hg_pos, Measure.rnDeriv_lt_top P Q]
      with θ h0 hu hg hlt
    have hug : u θ = g θ := (div_sub_one_sub_log_div_eq_zero_iff hu hg).1 h0
    dsimp [u] at hug
    rw [← hug, ENNReal.ofReal_toReal hlt.ne]
  have h_withDensity_eq : Q.withDensity (P.rnDeriv Q) = Pbar :=
    withDensity_congr_ae h_rn_eq
  have h_le_P : Pbar ≤ P := by
    rw [← h_withDensity_eq]
    exact Measure.withDensity_rnDeriv_le P Q
  exact (measure_eq_of_le_of_univ_eq h_le_P (by simp)).symm

/-- Helper computing the density ratio integral on
$\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$. -/
private lemma integrable_and_integral_ratio_eq_of_mem_mutualACDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ mutualACDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) :
    Integrable (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) Q ∧
      ∫ θ, (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ ∂Q =
        1 + (expectedEmpiricalRisk f ℓ z P -
          expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam)) / lam := by
  have hP_prob : IsProbabilityMeasure P := (mem_mutualACDomain_iff.1 hP).1
  have hPQ : P ≪ Q := (mem_mutualACDomain_iff.1 hP).2.2
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  have h_ae_ratio : (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) =ᵐ[Q]
      fun θ ↦ ((typeIIKFunction f ℓ z Q lam) * (P.rnDeriv Q θ).toReal +
        (P.rnDeriv Q θ).toReal * empiricalRisk f ℓ z θ) / lam := by
    filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hK] with θ hθ
    rw [typeIIGibbsDensity_def, div_div_eq_mul_div]
    ring
  have hInt_rn_L : Integrable (fun θ ↦ (P.rnDeriv Q θ).toReal * empiricalRisk f ℓ z θ) Q :=
    (integrable_toReal_rnDeriv_mul_iff hPQ).2 hintL
  have hInt_rn : Integrable (fun θ ↦ (P.rnDeriv Q θ).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have hInt_ratio : Integrable
      (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) Q :=
    (((hInt_rn.const_mul (typeIIKFunction f ℓ z Q lam)).add hInt_rn_L).div_const lam).congr
      h_ae_ratio.symm
  refine ⟨hInt_ratio, ?_⟩
  rw [integral_congr_ae h_ae_ratio, integral_div,
    integral_add (hInt_rn.const_mul _) hInt_rn_L,
    integral_const_mul, Measure.integral_toReal_rnDeriv hPQ, probReal_univ, mul_one,
    integral_toReal_rnDeriv_mul hPQ, ← expectedEmpiricalRisk_def,
    expectedEmpiricalRisk_typeIIGibbsMeasure hmeas hℓ hlam]
  have hlam_ne : lam ≠ 0 := hlam.1.ne'
  field_simp [hlam_ne]
  ring

/-- **Optimality of $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ on the
Ancillary Domain $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$** (Lemma 2): for all
$\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ and every probability measure
$P \in \bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with integrable empirical risk and finite
relative entropy $\mathsf{D}(Q \| P) < \infty$,
$$\mathsf{R}_{\boldsymbol{z}}\left(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}
\right) + \lambda \mathsf{D}\left(Q \,\|\,
\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}\right) \le
\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P).$$ -/
theorem typeIIObjective_typeIIGibbsMeasure_le_of_mem_mutualACDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ mutualACDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl_P : klDiv Q P ≠ ∞) :
    typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ≤
      typeIIObjective f ℓ z Q lam P := by
  obtain ⟨hInt_ratio, h_ratio_eq⟩ :=
    integrable_and_integral_ratio_eq_of_mem_mutualACDomain hmeas hℓ hlam hP hintL
  exact (typeIIObjective_comparison_core hmeas hℓ hlam
    (mutualACDomain_subset_typeIIDomain Q hP) hkl_P hInt_ratio h_ratio_eq.le).1

/-- **Uniqueness of the Type-II Solution on $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$**
(Lemma 2): a probability measure $P \in \bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ achieves
the minimum Type-II ERM-RER objective on $\bigcirc_Q$ if and only if
$P = \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_mutualACDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    {P : Measure M} (hP : P ∈ mutualACDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl_P : klDiv Q P ≠ ∞) :
    typeIIObjective f ℓ z Q lam P =
      typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ↔
        P = typeIIGibbsMeasure f ℓ z Q lam := by
  obtain ⟨hInt_ratio, h_ratio_eq⟩ :=
    integrable_and_integral_ratio_eq_of_mem_mutualACDomain hmeas hℓ hlam hP hintL
  exact (typeIIObjective_comparison_core hmeas hℓ hlam
    (mutualACDomain_subset_typeIIDomain Q hP) hkl_P hInt_ratio h_ratio_eq.le).2

/-- Helper bounding the density ratio integral on the full Type-II domain
$\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ whenever
$\forall \theta \in \mathcal{M},\, 0 \le \bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)$. -/
private lemma integrable_and_integral_ratio_le_of_mem_typeIIDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    (hK_nonneg : ∀ θ : M, 0 ≤ typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)
    {P : Measure M} (hP : P ∈ typeIIDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) :
    Integrable (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) Q ∧
      ∫ θ, (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ ∂Q ≤
        1 + (expectedEmpiricalRisk f ℓ z P -
          expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam)) / lam := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  set β := typeIIKFunction f ℓ z Q lam
  set P₀ := Q.withDensity (P.rnDeriv Q)
  have hP₀_le : P₀ ≤ P := Measure.withDensity_rnDeriv_le P Q
  have hInt_P : Integrable (fun θ ↦ β + empiricalRisk f ℓ z θ) P :=
    (integrable_const β).add hintL
  have hInt_P₀ : Integrable (fun θ ↦ β + empiricalRisk f ℓ z θ) P₀ :=
    hInt_P.mono_measure hP₀_le
  have hInt_Q_smul : Integrable
      (fun θ ↦ (P.rnDeriv Q θ).toReal * (β + empiricalRisk f ℓ z θ)) Q := by
    have h_iff := (integrable_withDensity_iff_integrable_smul₀'
      (Measure.measurable_rnDeriv P Q).aemeasurable (Measure.rnDeriv_lt_top P Q)).1 hInt_P₀
    simpa only [smul_eq_mul] using h_iff
  have h_ae_ratio : (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) =
      fun θ ↦ ((P.rnDeriv Q θ).toReal * (β + empiricalRisk f ℓ z θ)) / lam := by
    ext θ
    rw [typeIIGibbsDensity_def, div_div_eq_mul_div]
  have hInt_ratio : Integrable
      (fun θ ↦ (P.rnDeriv Q θ).toReal / typeIIGibbsDensity f ℓ z Q lam θ) Q := by
    rw [h_ae_ratio]
    exact hInt_Q_smul.div_const lam
  refine ⟨hInt_ratio, ?_⟩
  have h_int_P₀_le : ∫ θ, (β + empiricalRisk f ℓ z θ) ∂P₀ ≤
      ∫ θ, (β + empiricalRisk f ℓ z θ) ∂P :=
    integral_mono_measure hP₀_le (ae_of_all P hK_nonneg) hInt_P
  have h_int_P₀_eq : ∫ θ, (β + empiricalRisk f ℓ z θ) ∂P₀ =
      ∫ θ, (P.rnDeriv Q θ).toReal * (β + empiricalRisk f ℓ z θ) ∂Q := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv P Q).aemeasurable (Measure.rnDeriv_lt_top P Q)]
    simp only [smul_eq_mul]
  have h_int_P_eq : ∫ θ, (β + empiricalRisk f ℓ z θ) ∂P =
      β + expectedEmpiricalRisk f ℓ z P := by
    rw [integral_add (integrable_const β) hintL, integral_const, probReal_univ,
      smul_eq_mul, one_mul, expectedEmpiricalRisk_def]
  rw [h_ae_ratio, integral_div, ← h_int_P₀_eq]
  have h_div_le := div_le_div_of_nonneg_right (h_int_P₀_le.trans_eq h_int_P_eq) hlam.1.le
  refine h_div_le.trans_eq ?_
  rw [expectedEmpiricalRisk_typeIIGibbsMeasure hmeas hℓ hlam]
  have hlam_ne : lam ≠ 0 := hlam.1.ne'
  dsimp [β]
  field_simp [hlam_ne]
  ring

/-- **Global Optimality of $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ for
the Type-II ERM-RER Problem on $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$**
(Theorem 1): for all $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ such that
$\forall \theta \in \mathcal{M},\, 0 \le \bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)$ (in particular whenever $\bar{K}_{Q,\boldsymbol{z}}(\lambda)
\ge 0$ or $\forall \theta \in \mathcal{M},\, \delta^\star_{Q,\boldsymbol{z}} \le
\mathsf{L}_{\boldsymbol{z}}(\theta)$), the measure
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ minimizes the Type-II ERM-RER
objective $\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P)$ over all
$P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$. -/
theorem typeIIObjective_typeIIGibbsMeasure_le_of_mem_typeIIDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    (hK_nonneg : ∀ θ : M, 0 ≤ typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)
    {P : Measure M} (hP : P ∈ typeIIDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl_P : klDiv Q P ≠ ∞) :
    typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ≤
      typeIIObjective f ℓ z Q lam P := by
  obtain ⟨hInt_ratio, hratio_le⟩ :=
    integrable_and_integral_ratio_le_of_mem_typeIIDomain hmeas hℓ hlam hK_nonneg hP hintL
  exact (typeIIObjective_comparison_core hmeas hℓ hlam hP hkl_P hInt_ratio hratio_le).1

/-- **Uniqueness of the Type-II ERM-RER Solution on
$\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$** (Theorem 1): under
$\forall \theta \in \mathcal{M},\, 0 \le \bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)$, a probability measure
$P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ achieves the minimum Type-II
ERM-RER objective if and only if
$P = \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_typeIIDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    (hK_nonneg : ∀ θ : M, 0 ≤ typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)
    {P : Measure M} (hP : P ∈ typeIIDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl_P : klDiv Q P ≠ ∞) :
    typeIIObjective f ℓ z Q lam P =
      typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) ↔
        P = typeIIGibbsMeasure f ℓ z Q lam := by
  obtain ⟨hInt_ratio, hratio_le⟩ :=
    integrable_and_integral_ratio_le_of_mem_typeIIDomain hmeas hℓ hlam hK_nonneg hP hintL
  exact (typeIIObjective_comparison_core hmeas hℓ hlam hP hkl_P hInt_ratio hratio_le).2

/-- **Strict Suboptimality Outside $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$**
(Lemma 3, equation (27)): under $\forall \theta \in \mathcal{M},\, 0 \le
\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)$, every probability
measure $P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \setminus
\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ has strictly larger Type-II ERM-RER objective
than $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem typeIIObjective_typeIIGibbsMeasure_lt_of_mem_diff_mutualACDomain
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y}
    {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q)
    (hK_nonneg : ∀ θ : M, 0 ≤ typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)
    {P : Measure M} (hP : P ∈ typeIIDomain Q \ mutualACDomain Q)
    (hintL : Integrable (empiricalRisk f ℓ z) P) (hkl_P : klDiv Q P ≠ ∞) :
    typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) <
      typeIIObjective f ℓ z Q lam P := by
  refine lt_of_le_of_ne
    (typeIIObjective_typeIIGibbsMeasure_le_of_mem_typeIIDomain
      hmeas hℓ hlam hK_nonneg hP.1 hintL hkl_P) ?_
  intro h_eq
  have hP_eq := (typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_typeIIDomain
    hmeas hℓ hlam hK_nonneg hP.1 hintL hkl_P).1 h_eq.symm
  exact hP.2 (hP_eq.symm ▸ typeIIGibbsMeasure_mem_mutualACDomain hmeas hℓ hlam)

/-- **Counterexample to Unconditioned Theorem 1 and Lemma 3**: when the ERM minimizer
set $\mathcal{T}(\boldsymbol{z})$ lies outside the support of the reference measure $Q$ so that
$\inf_{\theta \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\theta) <
\delta^\star_{Q,\boldsymbol{z}}$,
there exist $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ (with
$\bar{K}_{Q,\boldsymbol{z}}(\lambda) < -\inf_{\theta \in \mathcal{M}}
\mathsf{L}_{\boldsymbol{z}}(\theta)$) and a probability measure
$P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \setminus
\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ whose Type-II ERM-RER objective is strictly
smaller than that of $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem counterexample_Theo_ERMType2RadNikMutualAbs :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ) (Q : Measure ℝ)
      (lam : ℝ) (P : Measure ℝ),
      IsLossFunction ℓ ∧ IsProbabilityMeasure Q ∧
      Measurable (empiricalRisk f ℓ z) ∧
      lam ∈ typeIIKSet f ℓ z Q ∧
      P ∈ typeIIDomain Q \ mutualACDomain Q ∧
      Integrable (empiricalRisk f ℓ z) P ∧
      klDiv Q P ≠ ∞ ∧ klDiv Q (typeIIGibbsMeasure f ℓ z Q lam) ≠ ∞ ∧
      typeIIObjective f ℓ z Q lam P <
        typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) := by
  let f : ℝ → ℝ → ℝ := fun θ _ ↦ θ
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  let z : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  let Q : Measure ℝ := Measure.dirac 10
  let lam : ℝ := 1
  let P : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 10
  have hℓ : IsLossFunction ℓ := ⟨fun y₁ y₂ ↦ abs_nonneg _, fun y ↦ by simp [ℓ]⟩
  have hQ_prob : IsProbabilityMeasure Q := Measure.dirac.isProbabilityMeasure
  have hL_eq : empiricalRisk f ℓ z = fun θ : ℝ ↦ |θ| := by
    ext θ
    simp [empiricalRisk, f, ℓ, z]
  have hmeas : Measurable (empiricalRisk f ℓ z) := by
    rw [hL_eq]
    exact measurable_norm
  have hL10 : empiricalRisk f ℓ z 10 = 10 := by
    rw [hL_eq]
    norm_num
  have hL0 : empiricalRisk f ℓ z 0 = 0 := by
    rw [hL_eq]
    norm_num
  have hdelta : deltaStar f ℓ z Q = 10 := by
    refine le_antisymm ?_ ?_
    · refine deltaStar_le_of_measure_pos (by norm_num) ?_
      dsimp [Q]
      rw [Measure.dirac_apply_of_mem]
      · exact zero_lt_one
      · rw [mem_riskSublevelSet_iff, hL10]
    · refine le_csInf (nonempty_deltaStar_set f ℓ z Q) ?_
      rintro δ ⟨_, hδ_pos⟩
      dsimp [Q] at hδ_pos
      by_contra hlt
      push Not at hlt
      have hnot : (10 : ℝ) ∉ riskSublevelSet f ℓ z δ := by
        rw [mem_riskSublevelSet_iff, hL10]
        linarith
      rw [Measure.dirac_apply' 10 (MeasurableSet.riskSublevelSet hmeas δ),
        indicator_of_notMem hnot] at hδ_pos
      exact lt_irrefl 0 hδ_pos
  have hlam_int : ∫ θ, lam / (-9 + empiricalRisk f ℓ z θ) ∂Q = 1 := by
    dsimp [Q, lam]
    rw [integral_dirac, hL10]
    norm_num
  have hlam_mem : lam ∈ typeIIKSet f ℓ z Q := by
    refine ⟨by norm_num [lam], -9, ?_, hlam_int⟩
    rw [hdelta]
    norm_num
  have hK_val : typeIIKFunction f ℓ z Q lam = -9 :=
    typeIIKFunction_eq_of_integral_eq_one hmeas.aemeasurable hℓ.1
      (by norm_num [lam]) (by rw [hdelta]; norm_num) hlam_int
  have hPbar_eq_Q : typeIIGibbsMeasure f ℓ z Q lam = Q := by
    rw [typeIIGibbsMeasure_def]
    have h_ae : (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)) =ᵐ[Q] 1 := by
      change ∀ᵐ θ ∂(Measure.dirac 10),
        ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ) = 1
      rw [ae_dirac_eq, Filter.eventually_pure, typeIIGibbsDensity_def, hK_val, hL10]
      norm_num [lam]
    rw [withDensity_congr_ae h_ae, withDensity_one]
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, ← one_div, ENNReal.add_halves]
  have hQP : Q ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hPs ↦ ?_
    simp only [P, add_apply, smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hPs
    exact hPs.2
  have hnot_PQ : ¬ P ≪ Q := by
    intro hPQ
    have hQ0 : Q {0} = 0 := by
      dsimp [Q]
      rw [Measure.dirac_apply' 10 (measurableSet_singleton 0),
        indicator_of_notMem (by norm_num : (10 : ℝ) ∉ ({0} : Set ℝ))]
    have hP0 : P {0} ≠ 0 := by
      simp [P]
    exact hP0 (hPQ hQ0)
  have hP_mem_diff : P ∈ typeIIDomain Q \ mutualACDomain Q := by
    refine ⟨⟨hP_prob, hQP⟩, fun hmut ↦ hnot_PQ (mem_mutualACDomain_iff.1 hmut).2.2⟩
  have hintL_P : Integrable (empiricalRisk f ℓ z) P := by
    have h0 : Integrable (empiricalRisk f ℓ z) (Measure.dirac 0) :=
      integrable_dirac (by simp [hL0])
    have h10 : Integrable (empiricalRisk f ℓ z) (Measure.dirac 10) :=
      integrable_dirac (by simp [hL10])
    exact (h0.smul_measure (by simp)).add_measure (h10.smul_measure (by simp))
  have hQ10 : Q {10} = 1 := by
    simp [Q]
  have hP10 : P {10} = 2⁻¹ := by
    simp [P]
  have hrn_10 : Q.rnDeriv P 10 = 2 := by
    have h_eq := Measure.setLIntegral_rnDeriv hQP {10}
    rw [lintegral_singleton, hQ10, hP10] at h_eq
    calc Q.rnDeriv P 10 = Q.rnDeriv P 10 * 2⁻¹ * 2 := by
          rw [mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
      _ = 1 * 2 := by rw [h_eq]
      _ = 2 := one_mul 2
  have hllr_10 : llr Q P 10 = Real.log 2 := by
    simp [llr_def, hrn_10]
  have hint_llr_QP : Integrable (llr Q P) Q := by
    dsimp [Q]
    exact integrable_dirac (by simp)
  have hkl_QP : klDiv Q P ≠ ∞ := klDiv_ne_top hQP hint_llr_QP
  have hkl_QPbar : klDiv Q (typeIIGibbsMeasure f ℓ z Q lam) ≠ ∞ := by
    rw [hPbar_eq_Q, klDiv_self]
    exact ENNReal.zero_ne_top
  have hObj_Pbar : typeIIObjective f ℓ z Q lam (typeIIGibbsMeasure f ℓ z Q lam) = 10 := by
    rw [hPbar_eq_Q, typeIIObjective_def, expectedEmpiricalRisk_def, klDiv_self,
      ENNReal.toReal_zero, mul_zero, add_zero]
    dsimp [Q]
    rw [integral_dirac, hL10]
  have hR_P : expectedEmpiricalRisk f ℓ z P = 5 := by
    rw [expectedEmpiricalRisk_def]
    dsimp [P]
    rw [integral_add_measure
      ((integrable_dirac (by simp [hL0])).smul_measure (by simp))
      ((integrable_dirac (by simp [hL10])).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, hL0, hL10]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    norm_num
  have hkl_toReal : (klDiv Q P).toReal = Real.log 2 := by
    rw [toReal_klDiv_of_measure_eq hQP (by simp)]
    dsimp [Q]
    rw [integral_dirac, hllr_10]
  have hObj_P : typeIIObjective f ℓ z Q lam P = 5 + Real.log 2 := by
    rw [typeIIObjective_def, hR_P, hkl_toReal]
    dsimp [lam]
    ring
  refine ⟨f, ℓ, z, Q, lam, P, hℓ, hQ_prob, hmeas, hlam_mem, hP_mem_diff,
    hintL_P, hkl_QP, hkl_QPbar, ?_⟩
  rw [hObj_P, hObj_Pbar]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end TypeIIOptimality

end Papers.arxiv_2306_07123
