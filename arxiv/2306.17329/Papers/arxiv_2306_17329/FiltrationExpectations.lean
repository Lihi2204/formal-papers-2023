module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17329.FiltrationMeasurability

/-!
# IPW Conditional Expectations, Lemma 1, and Exploration Concentration

This module proves the IPW weight integrability and conditional moment identities, Lemma 1, the
trace-class spectral expectation identities for
effective dimensions, and the $\epsilon$-greedy exploration mismatch conditional expectation and
Chebyshev variance concentration bound from Sections 7 and 7.3 of Arya and Sriperumbudur,
*Kernel $\epsilon$-Greedy for Multi-Armed Bandits with Covariates*, under standard Lean axioms.

## Main declarations

* `IsMABCFiltration.integrable_ipwWeight`, `IsMABCFiltration.condExp_ipwWeight_eq_one`,
  `IsMABCFiltration.integral_ipwWeight_mul_of_stronglyMeasurable`,
  `IsEpsGreedyMABCFiltration.condExp_ipwWeight_sq_le`: IPW weight integrability and conditional
  first and second moment bounds without a uniform propensity lower bound.
* `IsMABCFiltration.lemma1_unbiased_empiricalCovOp_inner`,
  `IsMABCFiltration.lemma1_unbiased_empiricalCovOp`: Lemma 1 ($\mathbb{E}[\hat{\Sigma}_{i,t}] =
  \Sigma$).
* `integral_inner_resolventOp_rkhsFeature_eq_effectiveDimOne`,
  `integral_inner_whitened_rkhsFeature_eq_effectiveDimTwo`: spectral quadratic-form expectations
  equal $N_{\Sigma,1}(\lambda)$ and $N_{\Sigma,2}(\lambda)$.
* `explorationMismatchInd`, `explorationMismatchCount`,
  `IsEpsGreedyMABCFiltration.condExp_explorationMismatchInd`,
  `IsEpsGreedyMABCFiltration.integral_sum_explorationMismatch_sub_sq_eq`,
  `IsEpsGreedyMABCFiltration.measureReal_explorationMismatch_le`: $\epsilon$-greedy exploration
  mismatch indicator, conditional mean $\epsilon_t$, variance $\sum \epsilon_t(1-\epsilon_t)$, and
  Chebyshev tail bound over any time subset $S \subseteq \{0, \ldots, T-1\}$.

## Source correspondence

* Section 7: `IsMABCFiltration.condExp_ipwWeight_eq_one`,
  `IsMABCFiltration.lemma1_unbiased_empiricalCovOp_inner`,
  `IsMABCFiltration.lemma1_unbiased_empiricalCovOp`.
* Section 7.3:
  `IsEpsGreedyMABCFiltration.condExp_explorationMismatchInd`,
  `IsEpsGreedyMABCFiltration.integral_sum_explorationMismatch_sub_sq_eq`,
  `IsEpsGreedyMABCFiltration.measureReal_explorationMismatch_le`.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
  InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2306_17329

/-- Second-moment Chebyshev/Markov tail inequality on a finite measure space. -/
theorem measureReal_gt_le_integral_sq_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ) {ξ : ℝ} (hξ : 0 < ξ) :
    μ.real {ω | ξ < g ω} ≤ (∫ ω, (g ω) ^ 2 ∂μ) / ξ ^ 2 := by
  have hsub : {ω | ξ < g ω} ⊆ {ω | ξ ^ 2 ≤ (g ω) ^ 2} := fun ω hω ↦
    pow_le_pow_left₀ hξ.le (le_of_lt hω) 2
  have hmarkov : ξ ^ 2 * μ.real {ω | ξ ^ 2 ≤ (g ω) ^ 2} ≤ ∫ ω, (g ω) ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (g ω)) hg_int (ξ ^ 2)
  rw [le_div_iff₀ (sq_pos_of_pos hξ), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ξ)).trans hmarkov

private theorem condExp_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {s : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (∑ i ∈ s, f i) μ := by
      have hfun : (∑ i ∈ s, f i) = fun a ↦ ∑ i ∈ s, f i a :=
        funext fun a ↦ Finset.sum_apply a s f
      exact hfun ▸ integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := condExp_add hfa hfs m
    exact hadd.trans (EventuallyEq.rfl.add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-! ### 1. IPW weight conditional expectations and Lemma 1 -/

section ConditionalExpectationsAndLemma1

variable {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]
variable {L T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Fin (T + 1)) m₀}
variable {X_cov : Fin T → Ω → X} {π : Fin T → Ω → Fin L → ℝ} {aHat : Fin T → Ω → Fin L}
variable {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}

/-- Every IPW weight $\hat{\tau}_{s,i} = I\{\hat{a}_s = i\} / \pi_s(i)$ is integrable with
respect to $\mu$ under `IsMABCFiltration`, without requiring a uniform positive lower bound on
$\pi_s(i)$. -/
theorem IsMABCFiltration.integrable_ipwWeight
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (s : Fin T) (i : Fin L) :
    Integrable (fun ω ↦ ipwWeight (π s ω) (aHat s ω) i) μ := by
  have hm : stepCovSigmaAlg ℱ X_cov s ≤ m₀ := stepCovSigmaAlg_le ℱ (h.cov_measurable s)
  let g : Ω → ℝ := {ω | aHat s ω = i}.indicator 1
  have hg_meas : Measurable g :=
    measurable_one.indicator
      ((h.arm_measurable s).mono (ℱ.le s.succ) le_rfl (MeasurableSet.singleton i))
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  let E : ℕ → Set Ω := fun n ↦ {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ π s ω i}
  have hE_meas : ∀ n : ℕ, MeasurableSet[stepCovSigmaAlg ℱ X_cov s] (E n) := fun n ↦
    (h.propensity_measurable s i) measurableSet_Ici
  let fn : ℕ → Ω → ℝ := fun n ω ↦ (E n).indicator (fun ω' ↦ 1 / π s ω' i) ω
  have hfn_meas : ∀ n : ℕ, StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s] (fn n) := fun n ↦ by
    have hm1 : Measurable[stepCovSigmaAlg ℱ X_cov s] (fun ω ↦ 1 / π s ω i) := by
      simp_rw [one_div]; exact measurable_inv.comp (h.propensity_measurable s i)
    exact (hm1.indicator (hE_meas n)).stronglyMeasurable
  have hfn_bound : ∀ n ω, ‖fn n ω * g ω‖ ≤ (n : ℝ) + 1 := fun n ω ↦ by
    have hnn : 0 ≤ fn n ω := by
      dsimp [fn]; rw [Set.indicator_apply]; split_ifs
      · exact one_div_nonneg.mpr (h.propensity_pos s i ω).le
      · exact le_rfl
    have hg0 : 0 ≤ g ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hg1 : g ω ≤ 1 := by dsimp [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hfn_le : fn n ω ≤ (n : ℝ) + 1 := by
      dsimp [fn]; rw [Set.indicator_apply]; split_ifs with hω
      · exact (one_div_le_one_div_of_le (by positivity) hω).trans_eq (by simp)
      · positivity
    rw [Real.norm_of_nonneg (mul_nonneg hnn hg0)]
    calc fn n ω * g ω ≤ ((n : ℝ) + 1) * 1 := mul_le_mul hfn_le hg1 hg0 (by positivity)
      _ = (n : ℝ) + 1 := mul_one _
  have hfn_g_int : ∀ n : ℕ, Integrable (fn n * g) μ := fun n ↦
    Integrable.of_bound
      ((hfn_meas n).mono hm |>.mul hg_meas.stronglyMeasurable).aestronglyMeasurable
      ((n : ℝ) + 1) (Eventually.of_forall fun ω ↦ hfn_bound n ω)
  have hbound_int : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((fn n * g) ω) ∂μ ≤ 1 := fun n ↦ by
    have h0 : 0 ≤ᵐ[μ] fn n * g := Eventually.of_forall fun ω ↦ by
      have hnn : 0 ≤ fn n ω := by
        dsimp [fn]; rw [Set.indicator_apply]; split_ifs
        · exact one_div_nonneg.mpr (h.propensity_pos s i ω).le
        · exact le_rfl
      exact mul_nonneg hnn (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfn_g_int n) h0]
    have hcond : μ[fn n * g | stepCovSigmaAlg ℱ X_cov s] =ᵐ[μ]
        fn n * μ[g | stepCovSigmaAlg ℱ X_cov s] :=
      condExp_mul_of_stronglyMeasurable_left (hfn_meas n) (hfn_g_int n) hg_int
    have hce_le : μ[fn n * g | stepCovSigmaAlg ℱ X_cov s] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hcond, h.condExp_arm_indicator s i] with ω hω1 hω2
      rw [hω1, Pi.mul_apply, hω2]
      dsimp [fn, E]; rw [Set.indicator_apply]; split_ifs
      · rw [one_div_mul_cancel (h.propensity_pos s i ω).ne']
      · norm_num
    have hint_le : (∫ ω, (fn n * g) ω ∂μ) ≤ 1 := by
      calc ∫ ω, (fn n * g) ω ∂μ
          = ∫ ω, μ[fn n * g | stepCovSigmaAlg ℱ X_cov s] ω ∂μ := (integral_condExp hm).symm
        _ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
            integral_mono_ae integrable_condExp (integrable_const 1) hce_le
        _ = 1 := by simp
    exact ENNReal.ofReal_le_one.mpr hint_le
  let w : Ω → ℝ := fun ω ↦ ipwWeight (π s ω) (aHat s ω) i
  have hw_meas : Measurable w :=
    (h.measurable_ipwWeight s i).mono (ℱ.le s.succ) le_rfl
  have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦ h.ipwWeight_nonneg s i ω
  have hw_sup : ∀ ω, ENNReal.ofReal (w ω) = ⨆ n : ℕ, ENNReal.ofReal ((fn n * g) ω) := fun ω ↦ by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h.propensity_pos s i ω)
      refine le_iSup_of_le n (le_of_eq ?_)
      have hmem : ω ∈ E n := hn.le
      dsimp [w, fn, g, ipwWeight_def]
      rw [Set.indicator_of_mem hmem]
      by_cases ha : aHat s ω = i <;> simp [ha, ipwWeight_def]
    · by_cases ha : aHat s ω = i
      · have hle : fn n ω ≤ 1 / π s ω i := by
          dsimp [fn]; rw [Set.indicator_apply]; split_ifs
          · exact le_rfl
          · exact one_div_nonneg.mpr (h.propensity_pos s i ω).le
        dsimp [w, g]; simp [ha]; simpa only [one_div] using hle
      · dsimp [w, g]; rw [ipwWeight_of_ne (π s ω) ha]; simp [ha]
  have hmono : Monotone (fun n ω ↦ ENNReal.ofReal ((fn n * g) ω)) := by
    intro n k hnk ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
    dsimp [fn, E]; simp_rw [Set.indicator_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hnk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
      exact h2 (hnk'.trans h1)
    · exact one_div_nonneg.mpr (h.propensity_pos s i ω).le
    · exact le_rfl
  have hl_meas : ∀ n : ℕ, Measurable (fun ω ↦ ENNReal.ofReal ((fn n * g) ω)) := fun n ↦
    (((hfn_meas n).mono hm |>.measurable.mul hg_meas)).ennreal_ofReal
  have hlt : ∫⁻ ω, ENNReal.ofReal (w ω) ∂μ < ∞ := by
    simp_rw [hw_sup]
    rw [lintegral_iSup hl_meas hmono]
    exact (iSup_le hbound_int).trans_lt (by norm_num)
  exact ⟨hw_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw_nonneg)).mpr hlt⟩

/-- Conditional expectation identity $\mathbb{E}[\hat{\tau}_{s,i} \mid \mathcal{F}_{s-1}, X_s] = 1$
almost surely. -/
theorem IsMABCFiltration.condExp_ipwWeight_eq_one
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (s : Fin T) (i : Fin L) :
    μ[fun ω ↦ ipwWeight (π s ω) (aHat s ω) i | stepCovSigmaAlg ℱ X_cov s] =ᵐ[μ] fun _ ↦ 1 := by
  let f : Ω → ℝ := fun ω ↦ 1 / π s ω i
  let g : Ω → ℝ := {ω | aHat s ω = i}.indicator 1
  have hf_meas : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s] f := by
    have hm1 : Measurable[stepCovSigmaAlg ℱ X_cov s] f := by
      dsimp [f]; simp_rw [one_div]; exact measurable_inv.comp (h.propensity_measurable s i)
    exact hm1.stronglyMeasurable
  have hg_meas : Measurable g :=
    measurable_one.indicator
      ((h.arm_measurable s).mono (ℱ.le s.succ) le_rfl (MeasurableSet.singleton i))
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hfg_eq : f * g = fun ω ↦ ipwWeight (π s ω) (aHat s ω) i := by
    ext ω; dsimp [f, g]; by_cases ha : aHat s ω = i <;> simp [ha, ipwWeight_def]
  have hfg_int : Integrable (f * g) μ := hfg_eq ▸ h.integrable_ipwWeight s i
  have hce := condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int hg_int
  rw [hfg_eq] at hce
  filter_upwards [hce, h.condExp_arm_indicator s i] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2]
  exact one_div_mul_cancel (h.propensity_pos s i ω).ne'

/-- Pulling out a bounded $\sigma(\mathcal{F}_{s-1}, X_s)$-strongly-measurable factor from an IPW
expectation: $\mathbb{E}[\hat{\tau}_{s,i} g] = \mathbb{E}[g]$. -/
theorem IsMABCFiltration.integral_ipwWeight_mul_of_stronglyMeasurable
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (s : Fin T) (i : Fin L)
    {g : Ω → ℝ} (hg_meas : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s] g)
    {C : ℝ} (hg_bdd : ∀ ω, |g ω| ≤ C) :
    (∫ ω, ipwWeight (π s ω) (aHat s ω) i * g ω ∂μ) = ∫ ω, g ω ∂μ := by
  have hm := stepCovSigmaAlg_le ℱ (h.cov_measurable s)
  have hw_int := h.integrable_ipwWeight s i
  have hgw_int : Integrable (fun ω ↦ g ω * ipwWeight (π s ω) (aHat s ω) i) μ :=
    hw_int.bdd_mul (hg_meas.mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
  have hce := condExp_mul_of_stronglyMeasurable_left hg_meas hgw_int hw_int
  have h_ae : μ[fun ω ↦ g ω * ipwWeight (π s ω) (aHat s ω) i | stepCovSigmaAlg ℱ X_cov s] =ᵐ[μ]
      g := by
    filter_upwards [hce, h.condExp_ipwWeight_eq_one s i] with ω h1 h2
    change μ[g * fun ω' ↦ ipwWeight (π s ω') (aHat s ω') i | stepCovSigmaAlg ℱ X_cov s] ω = g ω
    rw [h1, Pi.mul_apply, h2, mul_one]
  calc (∫ ω, ipwWeight (π s ω) (aHat s ω) i * g ω ∂μ)
      = ∫ ω, g ω * ipwWeight (π s ω) (aHat s ω) i ∂μ := by simp_rw [mul_comm]
    _ = ∫ ω, μ[fun ω' ↦ g ω' * ipwWeight (π s ω') (aHat s ω') i |
          stepCovSigmaAlg ℱ X_cov s] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, g ω ∂μ := integral_congr_ae h_ae

variable {A : Fin T → Ω → Fin L} {ε : Fin T → ℝ}

/-- Under `IsEpsGreedyMABCFiltration`, $\mathbb{E}[\hat{\tau}_{s,i}^2 \mid \mathcal{F}_{s-1}, X_s]
= 1 / \pi_s(i) \le (L - 1) / \epsilon_s$ almost surely. -/
theorem IsEpsGreedyMABCFiltration.condExp_ipwWeight_sq_le
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (s : Fin T) (i : Fin L) :
    μ[fun ω ↦ (ipwWeight (epsGreedyPropensity L (ε s) (A s ω)) (aHat s ω) i) ^ 2 |
        stepCovSigmaAlg ℱ X_cov s] ≤ᵐ[μ] fun _ ↦ ((L : ℝ) - 1) / ε s := by
  let πs : Ω → Fin L → ℝ := fun ω ↦ epsGreedyPropensity L (ε s) (A s ω)
  let f : Ω → ℝ := fun ω ↦ 1 / (πs ω i) ^ 2
  let g : Ω → ℝ := {ω | aHat s ω = i}.indicator 1
  have hf_meas : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s] f := by
    have hm1 : Measurable[stepCovSigmaAlg ℱ X_cov s] f := by
      dsimp [f]; simp_rw [one_div]
      exact measurable_inv.comp
        ((continuous_pow 2).measurable.comp (h.base.propensity_measurable s i))
    exact hm1.stronglyMeasurable
  have hg_meas : Measurable g :=
    measurable_one.indicator ((h.base.arm_measurable s).mono (ℱ.le s.succ) le_rfl
      (MeasurableSet.singleton i))
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hfg_eq : f * g = fun ω ↦ (ipwWeight (πs ω) (aHat s ω) i) ^ 2 := by
    ext ω; dsimp [f, g, πs]
    by_cases ha : aHat s ω = i <;> simp [ha, ipwWeight_def, one_div]
  have hw_bdd : ∀ ω, |ipwWeight (πs ω) (aHat s ω) i| ≤ ((L : ℝ) - 1) / ε s := fun ω ↦ by
    rw [abs_of_nonneg (h.base.ipwWeight_nonneg s i ω)]
    exact ipwWeight_le_of_epsGreedy h.two_le_arms (h.eps_pos s) (h.eps_le s) (A s ω) (aHat s ω) i
  have hfg_int : Integrable (f * g) μ := by
    rw [hfg_eq]
    have hmeas : Measurable (fun ω ↦ (ipwWeight (πs ω) (aHat s ω) i) ^ 2) :=
      ((h.base.measurable_ipwWeight s i).mono (ℱ.le s.succ) le_rfl).pow_const 2
    exact Integrable.of_bound hmeas.aestronglyMeasurable ((((L : ℝ) - 1) / ε s) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw_bdd ω) 2)
  have hce := condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int hg_int
  rw [hfg_eq] at hce
  filter_upwards [hce, h.base.condExp_arm_indicator s i] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2]
  have hpos : 0 < πs ω i := h.base.propensity_pos s i ω
  have h1 : (1 / (πs ω i) ^ 2) * πs ω i = 1 / πs ω i := by
    field_simp [hpos.ne']
  rw [h1]
  exact inv_epsGreedyPropensity_le h.two_le_arms (h.eps_pos s) (h.eps_le s) (A s ω) i

/-- **Lemma 1, bilinear form:**
$\mathbb{E}[\langle \hat{\Sigma}_{i,t} f, g \rangle_{\mathcal{H}}] = \langle \Sigma f, g
\rangle_{\mathcal{H}}$. -/
theorem IsMABCFiltration.lemma1_unbiased_empiricalCovOp_inner
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L)
    (f g : H) :
    (∫ ω, ⟪empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i)
        f, g⟫_ℝ ∂μ) = ⟪SigmaCov f, g⟫_ℝ := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hsum_eq : ∀ ω, ⟪empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i) f, g⟫_ℝ =
      (1 / (t : ℝ)) * ∑ s : Fin t,
        ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i *
          (f (X_cov (Fin.castLE ht_le s) ω) * g (X_cov (Fin.castLE ht_le s) ω)) := fun ω ↦ by
    rw [inner_empiricalCovOp]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [prefixFin_apply]; ring
  simp_rw [hsum_eq]
  have hterm_int : ∀ s : Fin t, Integrable (fun ω ↦
      ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i *
        (f (X_cov (Fin.castLE ht_le s) ω) * g (X_cov (Fin.castLE ht_le s) ω))) μ := fun s ↦ by
    let s' := Fin.castLE ht_le s
    have hfg_meas : Measurable (fun ω ↦ f (X_cov s' ω) * g (X_cov s' ω)) :=
      ((h.feat_measurable f).mul (h.feat_measurable g)).comp
        ((h.cov_measurable s').mono (ℱ.le s'.succ) le_rfl)
    simpa only [mul_comm] using (h.integrable_ipwWeight s' i).bdd_mul hfg_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |f (X_cov s' ω)| * |g (X_cov s' ω)|
            ≤ (Real.sqrt κ * ‖f‖) * (Real.sqrt κ * ‖g‖) :=
              mul_le_mul (hκ.abs_apply_le_sqrt_mul_norm f _) (hκ.abs_apply_le_sqrt_mul_norm g _)
                (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg f)))
  have hterm_val : ∀ s : Fin t, (∫ ω,
      ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i *
        (f (X_cov (Fin.castLE ht_le s) ω) * g (X_cov (Fin.castLE ht_le s) ω)) ∂μ) =
      ⟪SigmaCov f, g⟫_ℝ := fun s ↦ by
    let s' := Fin.castLE ht_le s
    have hfg_meas : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s']
        (fun ω ↦ f (X_cov s' ω) * g (X_cov s' ω)) :=
      (((h.feat_measurable f).mul (h.feat_measurable g)).comp
        (measurable_cov_stepCovSigmaAlg ℱ X_cov s')).stronglyMeasurable
    rw [h.integral_ipwWeight_mul_of_stronglyMeasurable s' i hfg_meas (C := κ * ‖f‖ * ‖g‖)
      fun ω ↦ ?_]
    · exact h.cov_exp s' f g
    · rw [abs_mul]
      calc |f (X_cov s' ω)| * |g (X_cov s' ω)|
          ≤ (Real.sqrt κ * ‖f‖) * (Real.sqrt κ * ‖g‖) :=
            mul_le_mul (hκ.abs_apply_le_sqrt_mul_norm f _) (hκ.abs_apply_le_sqrt_mul_norm g _)
              (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg f))
        _ = (Real.sqrt κ * Real.sqrt κ) * ‖f‖ * ‖g‖ := by ring
        _ = κ * ‖f‖ * ‖g‖ := by rw [Real.mul_self_sqrt hκ.kappa_nonneg]
  rw [integral_const_mul, (integral_finsetSum Finset.univ fun s _ ↦ hterm_int s)]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [ht_ne]

/-- **Lemma 1, Bochner operator form:**
$\mathbb{E}[\hat{\Sigma}_{i,t}] = \Sigma$ in `H →L[ℝ] H`. -/
theorem IsMABCFiltration.lemma1_unbiased_empiricalCovOp [SeparableSpace H]
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L) :
    (∫ ω, empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i) ∂μ) =
      SigmaCov := by
  let S : Ω → H →L[ℝ] H := fun ω ↦ empiricalCovOp H
    (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
    (fun s ↦ ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i)
  have hS_meas : AEStronglyMeasurable S μ :=
    ((h.stronglyMeasurable_empiricalCovOp_prefix ht_le i).mono (ℱ.le _)).aestronglyMeasurable
  have hbound_int : Integrable (fun ω ↦ (1 / (t : ℝ)) * ∑ s : Fin t,
      ipwWeight (π (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω) i * κ) μ :=
    ((integrable_finsetSum Finset.univ fun s _ ↦
      (h.integrable_ipwWeight (Fin.castLE ht_le s) i).mul_const κ)).const_mul _
  have hS_int : Integrable S μ := by
    refine hbound_int.mono' hS_meas (Eventually.of_forall fun ω ↦ ?_)
    dsimp [S]; rw [empiricalCovOp_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_))
      (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (h.ipwWeight_nonneg _ i ω)]
    exact mul_le_mul_of_nonneg_left (hκ.norm_rankOne_rkhsFeature_le _) (h.ipwWeight_nonneg _ i ω)
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [ContinuousLinearMap.integral_apply hS_int f]
  have hint_g : (∫ ω, ⟪S ω f, g⟫_ℝ ∂μ) = ⟪∫ ω, S ω f ∂μ, g⟫_ℝ := by
    have hcomm : (∫ ω, ⟪S ω f, g⟫_ℝ ∂μ) = ∫ ω, ⟪g, S ω f⟫_ℝ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [real_inner_comm])
    rw [hcomm, integral_inner (hS_int.apply_continuousLinearMap f) g, real_inner_comm g]
  rw [← hint_g]
  exact h.lemma1_unbiased_empiricalCovOp_inner hκ ht ht_le i f g

end ConditionalExpectationsAndLemma1

/-! ### 2. Spectral expectation identities for effective dimensions -/

section SpectralExpectationIdentities

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Expectation of the trace-class resolvent quadratic form equals $N_{\Sigma,1}(\lambda)$. -/
theorem integral_inner_resolventOp_rkhsFeature_eq_effectiveDimOne [SeparableSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x))
    {Y_cov : Ω → X} (hY_meas : Measurable Y_cov) {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    (hexp : ∀ f g : H, (∫ ω, f (Y_cov ω) * g (Y_cov ω) ∂μ) = ⟪SigmaCov f, g⟫_ℝ)
    {κ lam : ℝ} (hκ : IsBoundedRKHS H κ) (hlam : 0 < lam) :
    (∫ ω, ⟪resolventOp SigmaCov lam (rkhsFeature H (Y_cov ω)),
        rkhsFeature H (Y_cov ω)⟫_ℝ ∂μ) = effectiveDimOne SigmaCov lam := by
  obtain ⟨s, b, ν, hν₀, hν_sum, happ, _⟩ :=
    exists_eigenbasis_of_summable_singularValue hSigma hTr
  have heig : ∀ i : s, resolventOp SigmaCov lam (b i) = (ν i + lam)⁻¹ • b i := fun i ↦
    resolventOp_eigenvector hSigma hlam (hν₀ i) (happ i)
  have hc₀ : ∀ i : s, 0 ≤ (ν i + lam)⁻¹ := fun i ↦ inv_nonneg.mpr (by linarith [hν₀ i])
  have hcC : ∀ i : s, (ν i + lam)⁻¹ ≤ lam⁻¹ := fun i ↦
    inv_anti₀ hlam (le_add_of_nonneg_left (hν₀ i))
  rw [integral_eigenbasis_quad_eq_tsum hFeat hY_meas hexp hκ b hν₀ hν_sum happ hc₀ hcC heig,
    ← tsum_inner_resolventOp_comp_eq_effectiveDimOne hSigma hTr hlam b]
  refine tsum_congr fun i ↦ ?_
  rw [comp_apply, happ i, map_smul, heig i, smul_smul, inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one, mul_comm]

/-- Expectation of the whitened quadratic form equals $N_{\Sigma,2}(\lambda)$. -/
theorem integral_inner_whitened_rkhsFeature_eq_effectiveDimTwo [SeparableSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x))
    {Y_cov : Ω → X} (hY_meas : Measurable Y_cov) {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    (hexp : ∀ f g : H, (∫ ω, f (Y_cov ω) * g (Y_cov ω) ∂μ) = ⟪SigmaCov f, g⟫_ℝ)
    {κ lam : ℝ} (hκ : IsBoundedRKHS H κ) (hlam : 0 < lam) :
    let R := resolventSqrt SigmaCov lam
    let W := R ∘L SigmaCov ∘L R
    (∫ ω, ⟪W (R (rkhsFeature H (Y_cov ω))), R (rkhsFeature H (Y_cov ω))⟫_ℝ ∂μ) =
      effectiveDimTwo SigmaCov lam := by
  intro R W
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_resolventSqrt SigmaCov lam
  have hinner : ∀ u : H, ⟪W (R u), R u⟫_ℝ = ⟪(R ∘L W ∘L R) u, u⟫_ℝ := fun u ↦ by
    change ⟪W (R u), R u⟫_ℝ = ⟪R (W (R u)), u⟫_ℝ
    nth_rw 2 [← isSelfAdjoint_iff'.mp hR_sa]
    exact adjoint_inner_right R (W (R u)) u
  simp_rw [hinner]
  obtain ⟨s, b, ν, hν₀, hν_sum, happ, _⟩ :=
    exists_eigenbasis_of_summable_singularValue hSigma hTr
  let c : s → ℝ := fun i ↦ ν i / (ν i + lam) ^ 2
  have hc₀ : ∀ i : s, 0 ≤ c i := fun i ↦ div_nonneg (hν₀ i) (sq_nonneg _)
  have hcC : ∀ i : s, c i ≤ lam⁻¹ := fun i ↦ by
    have hpos : 0 < ν i + lam := by linarith [hν₀ i]
    calc ν i / (ν i + lam) ^ 2 ≤ (ν i + lam) / (ν i + lam) ^ 2 :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right hlam.le) (sq_nonneg _)
      _ = (ν i + lam)⁻¹ := by field_simp [hpos.ne']
      _ ≤ lam⁻¹ := inv_anti₀ hlam (le_add_of_nonneg_left (hν₀ i))
  have hWbi : ∀ i : s, W (b i) = (ν i / (ν i + lam)) • b i := fun i ↦ by
    have hpos : 0 < ν i + lam := by linarith [hν₀ i]
    simp only [W, R, comp_apply, resolventSqrt_eigenvector hSigma hlam (hν₀ i) (happ i), map_smul,
      happ i, smul_smul]
    congr 1
    have hne : Real.sqrt (ν i + lam) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; rw [Real.sq_sqrt hpos.le]
  have hA : ∀ i : s, (R ∘L W ∘L R) (b i) = c i • b i := fun i ↦ by
    have hpos : 0 < ν i + lam := by linarith [hν₀ i]
    have hne : Real.sqrt (ν i + lam) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (ν i + lam) * Real.sqrt (ν i + lam) = ν i + lam :=
      Real.mul_self_sqrt hpos.le
    change R (W (R (b i))) = c i • b i
    dsimp [R, c]
    rw [resolventSqrt_eigenvector hSigma hlam (hν₀ i) (happ i), map_smul, hWbi i,
      map_smul, map_smul, resolventSqrt_eigenvector hSigma hlam (hν₀ i) (happ i), smul_smul,
      smul_smul]
    congr 1
    calc (Real.sqrt (ν i + lam))⁻¹ * (ν i / (ν i + lam)) * (Real.sqrt (ν i + lam))⁻¹
        = ν i / ((Real.sqrt (ν i + lam) * Real.sqrt (ν i + lam)) * (ν i + lam)) := by
          field_simp [hne]
      _ = ν i / (ν i + lam) ^ 2 := by rw [hsq, sq]
  rw [integral_eigenbasis_quad_eq_tsum hFeat hY_meas hexp hκ b hν₀ hν_sum happ hc₀ hcC hA,
    ← sq_hilbertSchmidtNorm_whitened_eq_effectiveDimTwo hSigma hTr hlam,
    sq_hilbertSchmidtNorm_eq_tsum_norm_sq W b (hilbertSchmidtEnergy_whitened_ne_top hTr lam b)]
  refine tsum_congr fun i ↦ ?_
  have hpos : 0 < ν i + lam := by linarith [hν₀ i]
  rw [hWbi i, norm_smul, b.orthonormal.1 i, mul_one,
    Real.norm_of_nonneg (div_nonneg (hν₀ i) hpos.le)]
  dsimp [c]
  rw [div_pow]; ring

end SpectralExpectationIdentities

/-! ### 3. Exploration mismatch conditional mean, variance, and Chebyshev concentration -/

section ExplorationMismatchExpectation

/-- Indicator $I\{\hat{a} \ne A\} \in \{0, 1\}$ of a non-greedy exploration step. -/
def explorationMismatchInd {L : ℕ} (A aHat : Fin L) : ℝ := if aHat ≠ A then 1 else 0

theorem explorationMismatchInd_def {L : ℕ} (A aHat : Fin L) :
    explorationMismatchInd A aHat = if aHat ≠ A then 1 else 0 := by rfl

theorem explorationMismatchInd_nonneg {L : ℕ} (A aHat : Fin L) :
    0 ≤ explorationMismatchInd A aHat := by
  rw [explorationMismatchInd_def]; split_ifs <;> norm_num

theorem explorationMismatchInd_le_one {L : ℕ} (A aHat : Fin L) :
    explorationMismatchInd A aHat ≤ 1 := by
  rw [explorationMismatchInd_def]; split_ifs <;> norm_num

@[simp]
theorem explorationMismatchInd_sq {L : ℕ} (A aHat : Fin L) :
    (explorationMismatchInd A aHat) ^ 2 = explorationMismatchInd A aHat := by
  rw [explorationMismatchInd_def]; split_ifs <;> norm_num

/-- Total number of non-greedy exploration steps $\sum_{t=1}^T I\{\hat{a}_t \ne A_t\}$ over
horizon $T$. -/
def explorationMismatchCount {L T : ℕ} (A aHat : Fin T → Fin L) : ℝ :=
  ∑ t : Fin T, explorationMismatchInd (A t) (aHat t)

theorem explorationMismatchCount_def {L T : ℕ} (A aHat : Fin T → Fin L) :
    explorationMismatchCount A aHat = ∑ t : Fin T, explorationMismatchInd (A t) (aHat t) := by rfl

theorem explorationMismatchCount_nonneg {L T : ℕ} (A aHat : Fin T → Fin L) :
    0 ≤ explorationMismatchCount A aHat :=
  Finset.sum_nonneg fun t _ ↦ explorationMismatchInd_nonneg (A t) (aHat t)

theorem explorationMismatchCount_le_horizon {L T : ℕ} (A aHat : Fin T → Fin L) :
    explorationMismatchCount A aHat ≤ (T : ℝ) := by
  calc explorationMismatchCount A aHat
      ≤ ∑ _t : Fin T, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ explorationMismatchInd_le_one (A t) (aHat t)
    _ = (T : ℝ) := by simp

variable {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]
variable {L T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Fin (T + 1)) m₀}
variable {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin L}
variable {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}

omit [IsProbabilityMeasure μ] in
theorem IsEpsGreedyMABCFiltration.measurable_explorationMismatchInd
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (t : Fin T) :
    Measurable[ℱ t.succ] (fun ω ↦ explorationMismatchInd (A t ω) (aHat t ω)) := by
  have hA : Measurable[ℱ t.succ] (A t) :=
    (h.greedy_measurable t).mono (stepCovSigmaAlg_le_filtration_succ ℱ (h.base.cov_measurable t))
      le_rfl
  have heq : (fun ω ↦ explorationMismatchInd (A t ω) (aHat t ω)) =
      fun ω ↦ ∑ a : Fin L, ({ω' | A t ω' ≠ a}.indicator (1 : Ω → ℝ) ω) *
        ({ω' | aHat t ω' = a}.indicator (1 : Ω → ℝ) ω) := by
    ext ω
    rw [explorationMismatchInd_def, Finset.sum_eq_single (aHat t ω)
      (fun a _ ha ↦ by have hmem : ω ∉ {ω' | aHat t ω' = a} := fun h' ↦ ha h'.symm; simp [hmem])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp [Set.indicator_apply, ne_comm]
  rw [heq]
  refine Finset.measurable_sum (m := ℱ t.succ) Finset.univ fun a _ ↦ ?_
  have h1 : Measurable[ℱ t.succ] ({ω' | A t ω' ≠ a}.indicator (1 : Ω → ℝ)) :=
    (@measurable_const ℝ Ω _ (ℱ t.succ) 1).indicator (hA (MeasurableSet.singleton a).compl)
  have h2 : Measurable[ℱ t.succ] ({ω' | aHat t ω' = a}.indicator (1 : Ω → ℝ)) :=
    (@measurable_const ℝ Ω _ (ℱ t.succ) 1).indicator
      ((h.base.arm_measurable t) (MeasurableSet.singleton a))
  exact h1.mul h2

/-- **Section 7.3 conditional exploration probability (`\label{eq: expectation_indicator}`
repaired):** Under $\epsilon$-greedy selection,
$P(\hat{a}_t \ne A_t \mid \mathcal{F}_{t-1}, X_t) = \epsilon_t$ almost surely
(for any $L \ge 2$). -/
theorem IsEpsGreedyMABCFiltration.condExp_explorationMismatchInd
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (t : Fin T) :
    μ[fun ω ↦ explorationMismatchInd (A t ω) (aHat t ω) |
        stepCovSigmaAlg ℱ X_cov t] =ᵐ[μ] fun _ ↦ ε t := by
  let f : Fin L → Ω → ℝ := fun a ↦ {ω | A t ω ≠ a}.indicator 1
  let g : Fin L → Ω → ℝ := fun a ↦ {ω | aHat t ω = a}.indicator 1
  have hm : stepCovSigmaAlg ℱ X_cov t ≤ m₀ := stepCovSigmaAlg_le ℱ (h.base.cov_measurable t)
  have hf_meas : ∀ a : Fin L, StronglyMeasurable[stepCovSigmaAlg ℱ X_cov t] (f a) :=
    fun a ↦ ((@measurable_const ℝ Ω _ (stepCovSigmaAlg ℱ X_cov t) 1).indicator
      ((h.greedy_measurable t) (MeasurableSet.singleton a).compl)).stronglyMeasurable
  have hg_meas : ∀ a : Fin L, Measurable (g a) := fun a ↦
    measurable_one.indicator
      ((h.base.arm_measurable t).mono (ℱ.le t.succ) le_rfl (MeasurableSet.singleton a))
  have hg_int : ∀ a : Fin L, Integrable (g a) μ := fun a ↦
    Integrable.of_bound (hg_meas a).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [g]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hfg_int : ∀ a : Fin L, Integrable (f a * g a) μ := fun a ↦
    (hg_int a).bdd_mul (c := (1 : ℝ)) ((hf_meas a).mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hdecomp : (fun ω ↦ explorationMismatchInd (A t ω) (aHat t ω)) =
      ∑ a : Fin L, f a * g a := by
    ext ω
    simp only [Finset.sum_apply, Pi.mul_apply, f, g, explorationMismatchInd_def]
    rw [Finset.sum_eq_single (aHat t ω)
      (fun a _ ha ↦ by have hmem : ω ∉ {ω' | aHat t ω' = a} := fun h' ↦ ha h'.symm; simp [hmem])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp [Set.indicator_apply, ne_comm]
  have hce_sum : μ[∑ a : Fin L, f a * g a | stepCovSigmaAlg ℱ X_cov t] =ᵐ[μ]
      ∑ a : Fin L, μ[f a * g a | stepCovSigmaAlg ℱ X_cov t] :=
    condExp_finset_sum_local fun a _ ↦ hfg_int a
  have hterm : ∀ a : Fin L, μ[f a * g a | stepCovSigmaAlg ℱ X_cov t] =ᵐ[μ]
      fun ω ↦ f a ω * epsGreedyPropensity L (ε t) (A t ω) a := fun a ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hf_meas a) (hfg_int a) (hg_int a),
      h.base.condExp_arm_indicator t a] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
  have hall : μ[∑ a : Fin L, f a * g a | stepCovSigmaAlg ℱ X_cov t] =ᵐ[μ]
      ∑ a : Fin L, fun ω ↦ f a ω * epsGreedyPropensity L (ε t) (A t ω) a := by
    refine hce_sum.trans ?_
    exact (eventually_all.mpr hterm).mono fun ω hω ↦ by
      simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ ↦ hω a
  rw [hdecomp]
  filter_upwards [hall] with ω hω
  rw [hω, Finset.sum_apply]
  have hsum_erase :
      (∑ a : Fin L, f a ω * epsGreedyPropensity L (ε t) (A t ω) a) =
        ∑ a ∈ Finset.univ.erase (A t ω), epsGreedyPropensity L (ε t) (A t ω) a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (A t ω))]
    have hself : f (A t ω) ω * epsGreedyPropensity L (ε t) (A t ω) (A t ω) = 0 := by simp [f]
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : A t ω ≠ a := (Finset.mem_erase.mp ha).1.symm
    simp [f, hne]
  rw [hsum_erase, sum_epsGreedyPropensity_ne_greedy h.two_le_arms (ε t) (A t ω)]

theorem IsEpsGreedyMABCFiltration.integral_explorationMismatchInd
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (t : Fin T) :
    (∫ ω, explorationMismatchInd (A t ω) (aHat t ω) ∂μ) = ε t := by
  have hm := stepCovSigmaAlg_le ℱ (h.base.cov_measurable t)
  calc (∫ ω, explorationMismatchInd (A t ω) (aHat t ω) ∂μ)
      = ∫ ω, μ[fun ω' ↦ explorationMismatchInd (A t ω') (aHat t ω') |
          stepCovSigmaAlg ℱ X_cov t] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ _ω, ε t ∂μ := integral_congr_ae (h.condExp_explorationMismatchInd t)
    _ = ε t := by simp

theorem IsEpsGreedyMABCFiltration.integrable_sum_explorationMismatch_sub_sq
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (S : Finset (Fin T)) :
    Integrable (fun ω ↦
      (∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - ∑ t ∈ S, ε t) ^ 2) μ := by
  have hm : Measurable (fun ω ↦
      (∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - ∑ t ∈ S, ε t) ^ 2) :=
    ((Finset.measurable_sum S fun t _ ↦
      (h.measurable_explorationMismatchInd t).mono (ℱ.le t.succ) le_rfl).sub_const _).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((S.card : ℝ) + |∑ t ∈ S, ε t|) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc |∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - ∑ t ∈ S, ε t|
      ≤ |∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω)| + |∑ t ∈ S, ε t| := abs_sub _ _
    _ ≤ (∑ t ∈ S, |explorationMismatchInd (A t ω) (aHat t ω)|) + |∑ t ∈ S, ε t| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ _t ∈ S, (1 : ℝ)) + |∑ t ∈ S, ε t| := by
        refine add_le_add (Finset.sum_le_sum fun t _ ↦ ?_) le_rfl
        rw [abs_of_nonneg (explorationMismatchInd_nonneg _ _)]
        exact explorationMismatchInd_le_one _ _
    _ = (S.card : ℝ) + |∑ t ∈ S, ε t| := by simp

/-- **Exact martingale-difference variance identity for the exploration mismatch count** over any
subset $S \subseteq \{0, \ldots, T-1\}$ under `IsEpsGreedyMABCFiltration`. -/
theorem IsEpsGreedyMABCFiltration.integral_sum_explorationMismatch_sub_sq_eq
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (S : Finset (Fin T)) :
    (∫ ω, (∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - ∑ t ∈ S, ε t) ^ 2 ∂μ) =
      ∑ t ∈ S, ε t * (1 - ε t) := by
  let Z : Fin T → Ω → ℝ := fun t ω ↦ explorationMismatchInd (A t ω) (aHat t ω) - ε t
  have hZ_meas : ∀ t : Fin T, Measurable[ℱ t.succ] (Z t) := fun t ↦
    (h.measurable_explorationMismatchInd t).sub_const (ε t)
  have hZ_bdd : ∀ t : Fin T, ∀ ω, |Z t ω| ≤ 1 + |ε t| := fun t ω ↦ by
    dsimp [Z]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (explorationMismatchInd_nonneg _ _)]
    exact explorationMismatchInd_le_one _ _
  have hZ_int : ∀ s t : Fin T, Integrable (fun ω ↦ Z s ω * Z t ω) μ := fun s t ↦
    Integrable.of_bound
      ((((hZ_meas s).mono (ℱ.le s.succ) le_rfl).mul
        ((hZ_meas t).mono (ℱ.le t.succ) le_rfl)).aestronglyMeasurable)
      ((1 + |ε s|) * (1 + |ε t|)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hZ_bdd s ω) (hZ_bdd t ω) (abs_nonneg _) (by positivity))
  have hZ_ind_int : ∀ t : Fin T,
      Integrable (fun ω ↦ explorationMismatchInd (A t ω) (aHat t ω)) μ := fun t ↦
    Integrable.of_bound
      ((h.measurable_explorationMismatchInd t).mono (ℱ.le t.succ) le_rfl).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (explorationMismatchInd_nonneg _ _)]
        exact explorationMismatchInd_le_one _ _)
  have hdiag : ∀ t : Fin T, (∫ ω, (Z t ω) ^ 2 ∂μ) = ε t * (1 - ε t) := fun t ↦ by
    have hpt : ∀ ω, (Z t ω) ^ 2 =
        (1 - 2 * ε t) * explorationMismatchInd (A t ω) (aHat t ω) + (ε t) ^ 2 := fun ω ↦ by
      dsimp [Z]
      have hsq : explorationMismatchInd (A t ω) (aHat t ω) ^ 2 =
          explorationMismatchInd (A t ω) (aHat t ω) := explorationMismatchInd_sq _ _
      calc (explorationMismatchInd (A t ω) (aHat t ω) - ε t) ^ 2
          = explorationMismatchInd (A t ω) (aHat t ω) ^ 2 -
              2 * ε t * explorationMismatchInd (A t ω) (aHat t ω) + (ε t) ^ 2 := by ring
        _ = (1 - 2 * ε t) * explorationMismatchInd (A t ω) (aHat t ω) + (ε t) ^ 2 := by
            rw [hsq]; ring
    simp_rw [hpt]
    rw [integral_add ((hZ_ind_int t).const_mul _) (integrable_const _), integral_const_mul,
      h.integral_explorationMismatchInd t, MeasureTheory.integral_const, probReal_univ, one_smul]
    ring
  have horth_lt : ∀ {s t : Fin T}, s < t → (∫ ω, Z s ω * Z t ω ∂μ) = 0 := by
    intro s t hlt
    have hm : stepCovSigmaAlg ℱ X_cov t ≤ m₀ := stepCovSigmaAlg_le ℱ (h.base.cov_measurable t)
    have hZs_sm : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov t] (Z s) :=
      ((hZ_meas s).mono (filtration_succ_le_stepCovSigmaAlg_of_lt ℱ X_cov hlt)
        le_rfl).stronglyMeasurable
    have hZt_int : Integrable (Z t) μ := (hZ_ind_int t).sub (integrable_const _)
    have hce_mul := condExp_mul_of_stronglyMeasurable_left hZs_sm (hZ_int s t) hZt_int
    have hce_t : μ[Z t | stepCovSigmaAlg ℱ X_cov t] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hZ_ind_int t) (integrable_const (ε t)) (stepCovSigmaAlg ℱ X_cov t)
      filter_upwards [hsub, h.condExp_explorationMismatchInd t] with ω h1 h2
      change μ[(fun ω' ↦ explorationMismatchInd (A t ω') (aHat t ω')) - fun _ ↦ ε t |
        stepCovSigmaAlg ℱ X_cov t] ω = 0
      rw [h1, Pi.sub_apply, h2, condExp_const hm (ε t), sub_self]
    have hce_0 : μ[fun ω ↦ Z s ω * Z t ω | stepCovSigmaAlg ℱ X_cov t] =ᵐ[μ] 0 := by
      filter_upwards [hce_mul, hce_t] with ω h1 h2
      change μ[Z s * Z t | stepCovSigmaAlg ℱ X_cov t] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    calc (∫ ω, Z s ω * Z t ω ∂μ)
        = ∫ ω, μ[fun ω' ↦ Z s ω' * Z t ω' | stepCovSigmaAlg ℱ X_cov t] ω ∂μ :=
            (integral_condExp hm).symm
      _ = ∫ _ω, (0 : ℝ) ∂μ := integral_congr_ae hce_0
      _ = 0 := by simp
  have horth : ∀ p ∈ S.offDiag, (∫ ω, Z p.1 ω * Z p.2 ω ∂μ) = 0 := by
    rintro ⟨s, t⟩ hp
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact horth_lt hlt
    · exact absurd rfl (Finset.mem_offDiag.mp hp).2.2
    · simp_rw [mul_comm (Z s _) (Z t _)]
      exact horth_lt hgt
  have hpoint : ∀ ω, (∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - ∑ t ∈ S, ε t) ^ 2 =
      (∑ t ∈ S, (Z t ω) ^ 2) + ∑ p ∈ S.offDiag, Z p.1 ω * Z p.2 ω := fun ω ↦ by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag (s := S)),
      Finset.sum_diag]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp [Z]; ring
  have hsq_int : ∀ t : Fin T, Integrable (fun ω ↦ (Z t ω) ^ 2) μ := fun t ↦ by
    simpa only [sq] using hZ_int t t
  simp_rw [hpoint]
  rw [integral_add (integrable_finsetSum _ fun t _ ↦ hsq_int t)
      (integrable_finsetSum _ fun p _ ↦ hZ_int p.1 p.2),
    integral_finsetSum S (fun t _ ↦ hsq_int t),
    integral_finsetSum S.offDiag (fun p _ ↦ hZ_int p.1 p.2),
    Finset.sum_congr rfl (fun t _ ↦ hdiag t), Finset.sum_congr rfl horth,
    Finset.sum_const_zero, add_zero]

/-- Specialization of `integral_sum_explorationMismatch_sub_sq_eq` to the full horizon `Fin T`. -/
theorem IsEpsGreedyMABCFiltration.integral_explorationMismatchCount_sub_sq_eq
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) :
    (∫ ω, (explorationMismatchCount (fun t ↦ A t ω) (fun t ↦ aHat t ω) - ∑ t : Fin T, ε t) ^ 2
        ∂μ) = ∑ t : Fin T, ε t * (1 - ε t) := by
  simpa only [explorationMismatchCount_def] using
    h.integral_sum_explorationMismatch_sub_sq_eq Finset.univ

/-- **Chebyshev tail bound for the exploration mismatch count** over any non-empty subset
$S \subseteq \{0, \ldots, T-1\}$ under `IsEpsGreedyMABCFiltration`. -/
theorem IsEpsGreedyMABCFiltration.measureReal_explorationMismatch_le
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (S : Finset (Fin T)) (hS : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (∑ t ∈ S, ε t) + ((1 / δ) * ∑ t ∈ S, ε t) ^ (1 / (2 : ℝ)) <
        ∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω)} ≤ δ := by
  let sumEps : ℝ := ∑ t ∈ S, ε t
  have hsum_pos : 0 < sumEps := Finset.sum_pos (fun t _ ↦ h.eps_pos t) hS
  let ξ : ℝ := ((1 / δ) * sumEps) ^ (1 / (2 : ℝ))
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos (by positivity) _
  have hξ_sq : ξ ^ 2 = sumEps / δ := by
    dsimp [ξ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h12 : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [h12, Real.rpow_one, one_div_mul_eq_div]
  have hsub : {ω | sumEps + ξ < ∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω)} ⊆
      {ω | ξ < |∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - sumEps|} := by
    intro ω (hω : sumEps + ξ < ∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω))
    change ξ < |∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - sumEps|
    exact (by linarith : ξ < ∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - sumEps).trans_le
      (le_abs_self _)
  have hint_abs : Integrable (fun ω ↦
      |∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - sumEps| ^ 2) μ := by
    simpa only [sq_abs] using h.integrable_sum_explorationMismatch_sub_sq S
  have hmarkov := measureReal_gt_le_integral_sq_div hint_abs hξ_pos
  simp only [sq_abs] at hmarkov
  have hvar_le : (∫ ω, (∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω) - sumEps) ^ 2 ∂μ) ≤
      sumEps := by
    rw [h.integral_sum_explorationMismatch_sub_sq_eq S]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hε_pos := h.eps_pos t
    have hε_le_one : ε t ≤ 1 := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by have := h.two_le_arms; positivity
      exact (h.eps_le t).trans (div_le_one_of_le₀ (by linarith) hL_pos.le)
    nlinarith
  refine (measureReal_mono hsub).trans (hmarkov.trans ?_)
  rw [hξ_sq, div_le_iff₀ (div_pos hsum_pos hδ), mul_div_cancel₀ _ hδ.ne']
  exact hvar_le

end ExplorationMismatchExpectation

end Papers.arxiv_2306_17329
