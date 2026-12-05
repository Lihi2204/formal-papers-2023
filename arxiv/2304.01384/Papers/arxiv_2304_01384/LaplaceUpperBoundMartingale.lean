module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.LaplaceUpperBoundHelpers

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Martingale $L^2$ Bound and Marginal Difference Formula for Lemma 4.4(c)

This module proves the discrete martingale difference $L^2$ orthogonality bound
`IsFiltrationControlledChain.integral_martingale_diff_sq_le` and the integral representation
`controlledBeta_marginal23_sub_gamma_formula` for $\beta^n_{(2, 3)} - \gamma^n$, used in the
proof of Lemma 4.4 part `(c)` (`\label{lemchar}`, lines 830–895) of Amarjit Budhiraja, Adam
Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting
Markov chains* (`arXiv:2304.01384`). All results hold under standard Lean axioms.

## Main declarations and source correspondence

- Discrete martingale difference $L^2$ bound (`main.tex`, lines 870–890):
  `IsFiltrationControlledChain.integral_martingale_diff_sq_le`.
- Integral representation of $\int h\,d\beta^n_{(2,3)} - \int h\,d\gamma^n$ (`main.tex`,
  lines 850–875): `controlledBeta_marginal23_sub_gamma_formula`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

section MartingaleMarginalHelpers

/-- Orthogonal martingale-difference $L^2$ bound for adapted controlled Markov chains: for any
weights $w_k \in \mathbb{R}$, $E[(\sum_{k < n} w_k (\mathbf{1}_{\{\bar X_{k+1} = x\}} -
\bar\mu_{k+1}(x)))^2] \le \sum_{k < n} w_k^2$. -/
theorem IsFiltrationControlledChain.integral_martingale_diff_sq_le
    {S Ω' : Type*} [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S] {mΩ' : MeasurableSpace Ω'} {𝒢 : ℕ → MeasurableSpace Ω'}
    {x₀ : S} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Xbar : ℕ → Ω' → S}
    {mubar : ℕ → Ω' → ProbabilityMeasure S}
    (h𝒢 : IsFiltrationControlledChain 𝒢 x₀ P' Xbar mubar) (x : S)
    {n : ℕ} (w : ℕ → ℝ) :
    Integrable (fun ω ↦ (∑ k ∈ Finset.range n, w k *
      (({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) -
        probMass (mubar (k + 1) ω) x)) ^ 2) P' ∧
      ∫ ω, (∑ k ∈ Finset.range n, w k *
        (({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) -
          probMass (mubar (k + 1) ω) x)) ^ 2 ∂P' ≤
        ∑ k ∈ Finset.range n, (w k) ^ 2 := by
  let D : ℕ → Ω' → ℝ := fun k ω ↦
    ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) - probMass (mubar (k + 1) ω) x
  have hD_meas : ∀ k, Measurable (D k) := fun k ↦
    ((Measurable.of_discrete (f := ({x} : Set S).indicator (1 : S → ℝ))).comp
      (h𝒢.measurable_step (k + 1))).sub
      ((measurable_iff_forall_probMass.mp (h𝒢.measurable_mubar (k + 1))) x)
  have hD_𝒢succ : ∀ k, Measurable[𝒢 (k + 1)] (D k) := fun k ↦ by
    have h1 : Measurable[𝒢 (k + 1)]
        (fun ω ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω)) :=
      @Measurable.comp _ S ℝ (𝒢 (k + 1)) _ _ _ _
        (Measurable.of_discrete (f := ({x} : Set S).indicator (1 : S → ℝ)))
        (h𝒢.measurable_Xbar (k + 1))
    have h2 : Measurable[𝒢 (k + 1)] (fun ω ↦ probMass (mubar (k + 1) ω) x) :=
      @Measurable.comp Ω' (ProbabilityMeasure S) ℝ (𝒢 (k + 1)) _ _ _ _
        (continuous_probMass x).measurable
        ((h𝒢.measurable_mubar_succ k).mono (h𝒢.mono (Nat.le_succ k)) le_rfl)
    exact h1.sub h2
  have hD_bdd : ∀ k ω, |D k ω| ≤ 1 := fun k ω ↦ by
    dsimp only [D]
    have h1 := probMass_nonneg (mubar (k + 1) ω) x
    have h2 := probMass_le_one (mubar (k + 1) ω) x
    by_cases hx : Xbar (k + 1) ω = x
    · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_of_nonneg (by linarith)]; linarith
    · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg h1]; exact h2
  have hD_int : ∀ k, Integrable (D k) P' := fun k ↦
    Integrable.of_bound (hD_meas k).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hD_bdd k ω)
  have hS_𝒢 : ∀ m, Measurable[𝒢 m] (fun ω ↦ ∑ k ∈ Finset.range m, w k * D k ω) := fun m ↦ by
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    exact measurable_const.mul ((hD_𝒢succ k).mono (h𝒢.mono (Nat.succ_le_of_lt
      (Finset.mem_range.mp hk))) le_rfl)
  have hS_sq_int : ∀ m, Integrable (fun ω ↦ (∑ k ∈ Finset.range m, w k * D k ω) ^ 2) P' :=
    fun m ↦ by
      have hm : Measurable (fun ω ↦ (∑ k ∈ Finset.range m, w k * D k ω) ^ 2) :=
        ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hD_meas k)).pow_const 2)
      refine Integrable.of_bound hm.aestronglyMeasurable ((∑ k ∈ Finset.range m, |w k|) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs (∑ k ∈ Finset.range m, w k * D k ω)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg (w k)) (hD_bdd k ω)
  have hcross : ∀ (k : ℕ) (f : Ω' → ℝ), Measurable[𝒢 k] f →
      (∃ C : ℝ, ∀ ω, |f ω| ≤ C) → ∫ ω, f ω * D k ω ∂P' = 0 := by
    intro k f hf ⟨C, hC⟩
    have hf_amb : Measurable f := hf.mono (h𝒢.le_ambient k) le_rfl
    have hD_ind_zero : ∀ B : Set Ω', MeasurableSet[𝒢 k] B → ∫ ω in B, D k ω ∂P' = 0 := by
      intro B hB
      have hB_amb : MeasurableSet B := h𝒢.le_ambient k B hB
      have h1 :
          IntegrableOn (fun ω ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω)) B P' :=
        (Integrable.of_bound
          ((Measurable.of_discrete (f := ({x} : Set S).indicator (1 : S → ℝ))).comp
            (h𝒢.measurable_step (k + 1))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            by_cases hx : Xbar (k + 1) ω = x <;> simp [hx])).integrableOn
      have h2 : IntegrableOn (fun ω ↦ probMass (mubar (k + 1) ω) x) B P' :=
        (Integrable.of_bound
          (((measurable_iff_forall_probMass.mp
            (h𝒢.measurable_mubar (k + 1))) x).aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (probMass_nonneg _ x)]
            exact probMass_le_one _ x)).integrableOn
      rw [show (fun ω ↦ D k ω) = (fun ω ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) -
        probMass (mubar (k + 1) ω) x) from rfl, integral_sub h1 h2]
      have hind_eq : (∫ ω in B, ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) ∂P') =
          P'.real (B ∩ {ω | Xbar (k + 1) ω = x}) := by
        rw [← integral_indicator hB_amb]
        let Aset : Set Ω' := B ∩ {ω | Xbar (k + 1) ω = x}
        have hAset : MeasurableSet Aset :=
          hB_amb.inter ((h𝒢.measurable_step (k + 1)) (measurableSet_singleton x))
        have heq_ind :
            B.indicator (fun ω ↦ ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω)) =
            Aset.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases hω : ω ∈ B <;> by_cases hx : Xbar (k + 1) ω = x <;> simp [Aset, hω, hx]
        rw [heq_ind, integral_indicator hAset, setIntegral_const, smul_eq_mul, mul_one]
      rw [hind_eq, h𝒢.condProb_step k x B hB, sub_self]
    have hcond_D : P'[D k | 𝒢 k] =ᵐ[P'] 0 := by
      refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (h𝒢.le_ambient k)
        (hD_int k) (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
        (aestronglyMeasurable_zero (m := 𝒢 k))).symm
      simpa using (hD_ind_zero s hs).symm
    have hmul_int : Integrable (fun ω ↦ f ω * D k ω) P' :=
      Integrable.of_bound (hf_amb.mul (hD_meas k)).aestronglyMeasurable (max C 0)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg (f ω)) (hD_bdd k ω) |>.trans
            ((hC ω).trans (le_max_left C 0)))
    have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left
      (hf.stronglyMeasurable.aestronglyMeasurable) hmul_int (hD_int k)
    have hzero_ce : (fun ω ↦ f ω * P'[D k | 𝒢 k] ω) =ᵐ[P'] 0 :=
      hcond_D.mono fun ω hω ↦ by simp [hω]
    have hce_zero : P'[fun ω ↦ f ω * D k ω | 𝒢 k] =ᵐ[P'] 0 := hpull.trans hzero_ce
    calc ∫ ω, f ω * D k ω ∂P' = ∫ ω, P'[fun ω ↦ f ω * D k ω | 𝒢 k] ω ∂P' :=
          (integral_condExp (h𝒢.le_ambient k)).symm
      _ = ∫ _ : Ω', (0 : ℝ) ∂P' := integral_congr_ae hce_zero
      _ = 0 := by simp
  have hind_bound : ∀ m : ℕ, ∫ ω, (∑ k ∈ Finset.range m, w k * D k ω) ^ 2 ∂P' ≤
      ∑ k ∈ Finset.range m, (w k) ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (fun ω ↦ (∑ k ∈ Finset.range (m + 1), w k * D k ω) ^ 2) = fun ω ↦
          (∑ k ∈ Finset.range m, w k * D k ω) ^ 2 +
            2 * ((∑ k ∈ Finset.range m, w k * D k ω) * w m) * D m ω +
            (w m * D m ω) ^ 2 := funext fun ω ↦ by
        rw [Finset.sum_range_succ]; ring
      have hterm_bdd : ∃ C : ℝ, ∀ ω, |2 * ((∑ k ∈ Finset.range m, w k * D k ω) * w m)| ≤ C := by
        refine ⟨2 * ((∑ k ∈ Finset.range m, |w k|) * |w m|), fun ω ↦ ?_⟩
        rw [abs_mul, abs_of_nonneg two_pos.le, abs_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) two_pos.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hD_bdd k ω)
      have hmid_int :
          Integrable (fun ω ↦ 2 * ((∑ k ∈ Finset.range m, w k * D k ω) * w m) * D m ω) P' := by
        obtain ⟨C, hC⟩ := hterm_bdd
        have hm : Measurable (fun ω ↦ 2 * ((∑ k ∈ Finset.range m, w k * D k ω) * w m) * D m ω) :=
          ((measurable_const.mul ((Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul (hD_meas k)).mul measurable_const)).mul (hD_meas m))
        refine Integrable.of_bound hm.aestronglyMeasurable (max C 0)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hD_bdd m ω) |>.trans
              ((hC ω).trans (le_max_left C 0)))
      have hlast_int : Integrable (fun ω ↦ (w m * D m ω) ^ 2) P' := by
        refine Integrable.of_bound
          ((measurable_const.mul (hD_meas m)).pow_const 2).aestronglyMeasurable ((w m) ^ 2)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_sq, mul_pow]
        have hd2 : (D m ω) ^ 2 ≤ 1 := by
          rw [← sq_abs (D m ω)]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hD_bdd m ω) 2
        exact mul_le_of_le_one_right (sq_nonneg _) hd2
      have hmid_zero :
          ∫ ω, 2 * ((∑ k ∈ Finset.range m, w k * D k ω) * w m) * D m ω ∂P' = 0 :=
        hcross m _ (measurable_const.mul ((hS_𝒢 m).mul measurable_const)) hterm_bdd
      have hlast_le : ∫ ω, (w m * D m ω) ^ 2 ∂P' ≤ (w m) ^ 2 := by
        refine (integral_mono hlast_int (integrable_const ((w m) ^ 2)) fun ω ↦ ?_).trans_eq
          (by simp)
        rw [mul_pow]
        have hd2 : (D m ω) ^ 2 ≤ 1 := by
          rw [← sq_abs (D m ω)]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hD_bdd m ω) 2
        exact mul_le_of_le_one_right (sq_nonneg _) hd2
      rw [hsplit]
      have h12 : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, w k * D k ω) ^ 2 +
          2 * ((∑ k ∈ Finset.range m, w k * D k ω) * w m) * D m ω) P' :=
        (hS_sq_int m).add hmid_int
      rw [integral_add h12 hlast_int,
        integral_add (hS_sq_int m) hmid_int, hmid_zero, add_zero, Finset.sum_range_succ]
      exact add_le_add ih hlast_le
  exact ⟨hS_sq_int n, hind_bound n⟩

/-- Explicit martingale-difference representation of $\int h\,d\beta^n_{(2, 3)}(\{x\} \times \cdot)
- \int h\,d\gamma^n(\{x\} \times \cdot)$ when `ccSupportBound h ≤ harmonicTime n`. -/
theorem controlledBeta_marginal23_sub_gamma_formula
    {S Ω' : Type*} [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (Xbar : ℕ → Ω' → S) (mubar : ℕ → Ω' → ProbabilityMeasure S)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω') (x : S) (h : C_c(ℝ≥0, ℝ))
    (hTn : (ccSupportBound h : ℝ) ≤ harmonicTime n) :
    let bcf : (S × ℝ≥0) →ᵇ ℝ := liftBcf1 x h
    let bcf23 : (S × S × ℝ≥0) →ᵇ ℝ :=
      bcf.compContinuous ⟨fun q ↦ (q.2.1, q.2.2), continuous_snd⟩
    let w : ℕ → ℝ := fun k ↦
      (n : ℝ)⁻¹ * ∫ s in harmonicTime k..harmonicTime (k + 1),
        stepWeight s * h (Real.toNNReal (harmonicTime n - s))
    (∫ q, bcf23 q ∂(controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0))) -
        ∫ q, bcf q ∂(controlledGamma Xbar hn ω : Measure (S × ℝ≥0)) =
      -(∑ k ∈ Finset.range n, w k *
        (({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) -
          probMass (mubar (k + 1) ω) x)) := by
  classical
  cases nonempty_fintype S
  intro bcf bcf23 w
  let T : ℝ≥0 := ccSupportBound h
  have hcont_h : Continuous (fun u : ℝ ↦ h (Real.toNNReal u)) :=
    (map_continuous h).comp continuous_real_toNNReal
  have hm_idx : Measurable (fun s : ℝ≥0 ↦ stepIndex (harmonicTime n - (s : ℝ))) :=
    measurable_stepIndex.comp (measurable_const.sub measurable_coe_nnreal_real)
  let ρ_β23 : ℝ≥0 → ℝ := fun s ↦
    harmonicDiscountDensity n s * probMass (mubar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω) x
  let ρ_γ : ℝ≥0 → ℝ := fun s ↦
    if (s : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
    then harmonicDiscountDensity n s else 0
  have hρ_β23_meas : Measurable ρ_β23 :=
    (measurable_harmonicDiscountDensity n).mul
      ((Measurable.of_discrete (f := fun j ↦ probMass (mubar (j + 1) ω) x)).comp hm_idx)
  have hρ_γ_meas : Measurable ρ_γ :=
    Measurable.ite
      ((measurableSet_lt measurable_coe_nnreal_real measurable_const).inter
        (((Measurable.of_discrete (f := fun j ↦ Xbar (j + 1) ω)).comp hm_idx)
          (measurableSet_singleton x)))
      (measurable_harmonicDiscountDensity n) measurable_const
  have hρ_β23_nn : ∀ s, 0 ≤ ρ_β23 s := fun s ↦
    mul_nonneg (harmonicDiscountDensity_nonneg _ _) (probMass_nonneg _ x)
  have hρ_γ_nn : ∀ s, 0 ≤ ρ_γ s := fun s ↦ by
    dsimp [ρ_γ]; split_ifs
    · exact harmonicDiscountDensity_nonneg _ _
    · exact le_rfl
  have h_β23_spec : ∀ {B : Set ℝ≥0}, MeasurableSet B →
      (fiberMeasure1 (marginal23Prob (controlledBeta Xbar mubar hn ω) :
        Measure (S × ℝ≥0)) x : Measure ℝ≥0) B =
        ∫⁻ s in B, ENNReal.ofReal (ρ_β23 s) ∂nnrealLebesgue := fun {B} hB ↦ by
    rw [fiberMeasure1_apply _ x hB]
    change ((controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)).map Prod.snd)
      ({x} ×ˢ B) = _
    rw [Measure.map_apply measurable_snd ((measurableSet_singleton x).prod hB)]
    have hpre : Prod.snd ⁻¹' ({x} ×ˢ B) =
        ⋃ a ∈ (Finset.univ : Finset S), ({a} : Set S) ×ˢ (({x} : Set S) ×ˢ B) := by
      ext ⟨a, b, s⟩; simp
    rw [hpre, measure_biUnion_finset (fun a _ b _ hab ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (Set.eq_of_mem_singleton h1.1 ▸
        Set.eq_of_mem_singleton h2.1))
      (fun a _ ↦ (measurableSet_singleton a).prod ((measurableSet_singleton x).prod hB))]
    simp_rw [controlledBeta_apply_singleton_prod _ _ hn ω _ x hB]
    have hind_meas : ∀ a : S, Measurable (fun u : ℝ≥0 ↦
        {u_1 : ℝ≥0 | Xbar (stepIndex (harmonicTime n - (u_1 : ℝ))) ω = a}.indicator
          (fun u_1 ↦ ENNReal.ofReal (harmonicDiscountDensity n u_1 *
            probMass (mubar (stepIndex (harmonicTime n - (u_1 : ℝ)) + 1) ω) x)) u) :=
      fun a ↦ hρ_β23_meas.ennreal_ofReal.indicator
        (((Measurable.of_discrete (f := fun j ↦ Xbar j ω)).comp hm_idx)
          (measurableSet_singleton a))
    rw [← lintegral_finsetSum _ fun a _ ↦ hind_meas a]
    refine setLIntegral_congr_fun hB fun s _ ↦ ?_
    rw [Finset.sum_eq_single (Xbar (stepIndex (harmonicTime n - (s : ℝ))) ω)]
    · simp [ρ_β23]
    · intro a _ ha; simp [ha.symm]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have h_γ_spec : ∀ {B : Set ℝ≥0}, MeasurableSet B →
      (fiberMeasure1 (controlledGamma Xbar hn ω : Measure (S × ℝ≥0)) x : Measure ℝ≥0) B =
        ∫⁻ s in B, ENNReal.ofReal (ρ_γ s) ∂nnrealLebesgue := fun {B} hB ↦ by
    rw [fiberMeasure1_apply _ x hB, controlledGamma_apply_singleton_prod _ hn ω x hB]
    refine setLIntegral_congr_fun hB fun s _ ↦ ?_
    by_cases hx_eq : Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
    · by_cases hlt : (s : ℝ) < harmonicTime n
      · simp [ρ_γ, hx_eq, hlt]
      · simp [ρ_γ, harmonicDiscountDensity_apply, hx_eq, hlt]
    · simp [ρ_γ, hx_eq]
  have h_int23 : (∫ q, bcf23 q ∂(controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0))) =
      ∫ u in (0 : ℝ)..(T : ℝ), ρ_β23 (Real.toNNReal u) * h (Real.toNNReal u) := by
    have hmap : ∫ w, bcf w ∂((controlledBeta Xbar mubar hn ω :
        Measure (S × S × ℝ≥0)).map Prod.snd) =
        ∫ q, bcf23 q ∂(controlledBeta Xbar mubar hn ω : Measure (S × S × ℝ≥0)) :=
      integral_map measurable_snd.aemeasurable bcf.continuous.aestronglyMeasurable
    change _ = _
    rw [← hmap]
    change (∫ w, bcf w ∂(marginal23Prob (controlledBeta Xbar mubar hn ω) : Measure (S × ℝ≥0))) = _
    rw [← integral_fiberMeasure1_prob]
    exact integral_cc_of_nnrealDensity hρ_β23_meas hρ_β23_nn h_β23_spec h
      (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
  have h_intγ : (∫ w, bcf w ∂(controlledGamma Xbar hn ω : Measure (S × ℝ≥0))) =
      ∫ u in (0 : ℝ)..(T : ℝ), ρ_γ (Real.toNNReal u) * h (Real.toNNReal u) := by
    rw [← integral_fiberMeasure1_prob]
    exact integral_cc_of_nnrealDensity hρ_γ_meas hρ_γ_nn h_γ_spec h
      (fun s hs ↦ apply_eq_zero_of_ge_ccSupportBound h hs.le)
  have hρ_β23_le : ∀ s, ρ_β23 s ≤ (n : ℝ)⁻¹ * stepWeight (harmonicTime n) := fun s ↦ by
    dsimp [ρ_β23]; rw [harmonicDiscountDensity_apply]
    by_cases hlt : (s : ℝ) < harmonicTime n
    · simp only [hlt, ↓reduceIte]
      refine (mul_le_of_le_one_right (mul_nonneg (by positivity) (stepWeight_pos _).le)
        (probMass_le_one _ x)).trans ?_
      exact mul_le_mul_of_nonneg_left (stepWeight_mono (sub_le_self _ (NNReal.coe_nonneg _)))
        (by positivity)
    · simp only [hlt, ↓reduceIte, zero_mul]
      exact mul_nonneg (by positivity) (stepWeight_pos _).le
  have hρ_γ_le : ∀ s, ρ_γ s ≤ (n : ℝ)⁻¹ * stepWeight (harmonicTime n) := fun s ↦ by
    dsimp [ρ_γ]; rw [harmonicDiscountDensity_apply]
    by_cases hcond : (s : ℝ) < harmonicTime n ∧
        Xbar (stepIndex (harmonicTime n - (s : ℝ)) + 1) ω = x
    · simp only [hcond, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (stepWeight_mono (sub_le_self _ (NNReal.coe_nonneg _)))
        (by positivity)
    · simp only [hcond, ↓reduceIte]
      exact mul_nonneg (by positivity) (stepWeight_pos _).le
  have hi1 := intervalIntegrable_nnrealDensity_mul hρ_β23_meas hρ_β23_nn hρ_β23_le hcont_h 0 (T : ℝ)
  have hi2 := intervalIntegrable_nnrealDensity_mul hρ_γ_meas hρ_γ_nn hρ_γ_le hcont_h 0 (T : ℝ)
  let D : ℕ → ℝ := fun k ↦
    ({x} : Set S).indicator (1 : S → ℝ) (Xbar (k + 1) ω) - probMass (mubar (k + 1) ω) x
  have hm_rev : Measurable (fun u : ℝ ↦ harmonicTime n - u) := measurable_const.sub measurable_id
  have hdiff_eq : (∫ u in (0 : ℝ)..(T : ℝ), ρ_β23 (Real.toNNReal u) * h (Real.toNNReal u)) -
      (∫ u in (0 : ℝ)..(T : ℝ), ρ_γ (Real.toNNReal u) * h (Real.toNNReal u)) =
      -(∫ u in (0 : ℝ)..harmonicTime n,
        ((n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u))) *
          D (stepIndex (harmonicTime n - u))) := by
    rw [← intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
      intervalIntegral.integral_of_le (harmonicTime_nonneg n),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_neg]
    have hsub_on : Ioo (0 : ℝ) (T : ℝ) ⊆ Ioo (0 : ℝ) (harmonicTime n) :=
      Ioo_subset_Ioo_right hTn
    have hm_f : Measurable (fun u : ℝ ↦
        -((n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u)) *
          D (stepIndex (harmonicTime n - u)))) :=
      (((measurable_const.mul ((measurable_stepWeight.comp hm_rev).mul
        hcont_h.measurable)).mul
        ((Measurable.of_discrete (f := D)).comp
          (measurable_stepIndex.comp hm_rev))).neg)
    obtain ⟨M_h, hM_h⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := harmonicTime n)).exists_bound_of_continuousOn
        hcont_h.continuousOn
    have hsplit_int : IntegrableOn (fun u : ℝ ↦
        -((n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u)) *
          D (stepIndex (harmonicTime n - u)))) (Ioo (0 : ℝ) (harmonicTime n)) := by
      refine ⟨hm_f.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded
        (C := (n : ℝ)⁻¹ * stepWeight (harmonicTime n) * max M_h 0) measure_Ioo_lt_top ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_neg,
        show (n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u)) *
            D (stepIndex (harmonicTime n - u)) =
          ((n : ℝ)⁻¹ * stepWeight (harmonicTime n - u)) * h (Real.toNNReal u) *
            D (stepIndex (harmonicTime n - u)) by ring,
        abs_mul, abs_mul]
      have hsw_bd : |(n : ℝ)⁻¹ * stepWeight (harmonicTime n - u)| ≤
          (n : ℝ)⁻¹ * stepWeight (harmonicTime n) := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (stepWeight_pos _).le)]
        exact mul_le_mul_of_nonneg_left (stepWeight_mono (by linarith [hu.1])) (by positivity)
      have hh_bd : |h (Real.toNNReal u)| ≤ max M_h 0 :=
        (Real.norm_eq_abs _ ▸ hM_h u ⟨hu.1.le, hu.2.le⟩).trans (le_max_left _ _)
      have hD_bd : |D (stepIndex (harmonicTime n - u))| ≤ 1 := by
        dsimp only [D]
        have h1 := probMass_nonneg (mubar (stepIndex (harmonicTime n - u) + 1) ω) x
        have h2 := probMass_le_one (mubar (stepIndex (harmonicTime n - u) + 1) ω) x
        by_cases hx : Xbar (stepIndex (harmonicTime n - u) + 1) ω = x
        · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_of_nonneg (by linarith)]; linarith
        · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg h1]; exact h2
      calc |(n : ℝ)⁻¹ * stepWeight (harmonicTime n - u)| * |h (Real.toNNReal u)| *
            |D (stepIndex (harmonicTime n - u))|
          ≤ ((n : ℝ)⁻¹ * stepWeight (harmonicTime n)) * max M_h 0 * 1 :=
            mul_le_mul (mul_le_mul hsw_bd hh_bd (abs_nonneg _)
              (mul_nonneg (by positivity) (stepWeight_pos _).le)) hD_bd (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by positivity) (stepWeight_pos _).le) (le_max_right _ _))
        _ = (n : ℝ)⁻¹ * stepWeight (harmonicTime n) * max M_h 0 := mul_one _
    have hlhs_int : IntegrableOn (fun u : ℝ ↦
        ρ_β23 (Real.toNNReal u) * h (Real.toNNReal u) -
          ρ_γ (Real.toNNReal u) * h (Real.toNNReal u)) (Ioo (0 : ℝ) (T : ℝ)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg T)).mp
        (hi1.sub hi2)).congr_set_ae Ioo_ae_eq_Ioc
    have hind1 : (∫ u in Ioo (0 : ℝ) (T : ℝ),
        ρ_β23 (Real.toNNReal u) * h (Real.toNNReal u) -
          ρ_γ (Real.toNNReal u) * h (Real.toNNReal u)) =
        ∫ u : ℝ, (Ioo (0 : ℝ) (T : ℝ)).indicator (fun u ↦
          ρ_β23 (Real.toNNReal u) * h (Real.toNNReal u) -
            ρ_γ (Real.toNNReal u) * h (Real.toNNReal u)) u :=
      (integral_indicator measurableSet_Ioo).symm
    have hind2 : (∫ u in Ioo (0 : ℝ) (harmonicTime n),
        -((n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u)) *
          D (stepIndex (harmonicTime n - u)))) =
        ∫ u : ℝ, (Ioo (0 : ℝ) (harmonicTime n)).indicator (fun u ↦
          -((n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u)) *
            D (stepIndex (harmonicTime n - u)))) u :=
      (integral_indicator measurableSet_Ioo).symm
    rw [hind1, hind2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases huT : u ∈ Ioo (0 : ℝ) (T : ℝ)
    · have hu0 : 0 ≤ u := huT.1.le
      have hcoe : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu0
      have hlt : u < harmonicTime n := huT.2.trans_le hTn
      have huN : u ∈ Ioo (0 : ℝ) (harmonicTime n) := hsub_on huT
      rw [Set.indicator_of_mem huT, Set.indicator_of_mem huN]
      dsimp only [ρ_β23, ρ_γ, D]
      rw [harmonicDiscountDensity_apply, hcoe]
      by_cases hx : Xbar (stepIndex (harmonicTime n - u) + 1) ω = x
      · simp [hlt, hx]; ring
      · simp [hlt, hx]; ring
    · rw [Set.indicator_of_notMem huT]
      by_cases huN : u ∈ Ioo (0 : ℝ) (harmonicTime n)
      · rw [Set.indicator_of_mem huN]
        have hge : (T : ℝ) ≤ u := by
          by_contra! hlt
          exact huT ⟨huN.1, hlt⟩
        have hh0 : h (Real.toNNReal u) = 0 := by
          have hge_coe : T ≤ Real.toNNReal u := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal u huN.1.le]; exact hge
          exact apply_eq_zero_of_ge_ccSupportBound h hge_coe
        simp [hh0]
      · rw [Set.indicator_of_notMem huN]
  rw [h_int23, h_intγ, hdiff_eq]
  congr 1
  have hcomp_sub : (∫ u in (0 : ℝ)..harmonicTime n,
      ((n : ℝ)⁻¹ * (stepWeight (harmonicTime n - u) * h (Real.toNNReal u))) *
        D (stepIndex (harmonicTime n - u))) =
      ∫ s in (0 : ℝ)..harmonicTime n,
        ((n : ℝ)⁻¹ * (stepWeight s * h (Real.toNNReal (harmonicTime n - s)))) *
          D (stepIndex s) := by
    have heq := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ ((n : ℝ)⁻¹ * (stepWeight s * h (Real.toNNReal (harmonicTime n - s)))) *
        D (stepIndex s)) (harmonicTime n) (a := (0 : ℝ)) (b := harmonicTime n)
    simp only [sub_zero, sub_self, sub_sub_cancel] at heq
    exact heq
  rw [hcomp_sub]
  have hi_s : ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ ((n : ℝ)⁻¹ * (stepWeight s * h (Real.toNNReal (harmonicTime n - s)))) *
        D (stepIndex s)) volume a b := fun a b ↦ by
    have hi_cont : Continuous (fun s : ℝ ↦ h (Real.toNNReal (harmonicTime n - s))) :=
      hcont_h.comp (continuous_const.sub continuous_id)
    have h1 := ((intervalIntegrable_comp_stepIndex (fun k ↦ ((k : ℝ) + 2) * D k) a
      b).continuousOn_mul hi_cont.continuousOn).const_mul (n : ℝ)⁻¹
    refine h1.congr fun s _ ↦ ?_
    rw [stepWeight_def]; ring
  have hrec : ∀ m : ℕ, (∫ s in (0 : ℝ)..harmonicTime m,
      ((n : ℝ)⁻¹ * (stepWeight s * h (Real.toNNReal (harmonicTime n - s)))) *
        D (stepIndex s)) =
      ∑ k ∈ Finset.range m, w k * D k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_s 0 (harmonicTime m))
        (hi_s (harmonicTime m) (harmonicTime (m + 1))), ih, Finset.sum_range_succ]
      congr 1
      have hae : ∀ᵐ s ∂volume, s ∈ uIoc (harmonicTime m) (harmonicTime (m + 1)) →
          ((n : ℝ)⁻¹ * (stepWeight s * h (Real.toNNReal (harmonicTime n - s)))) *
            D (stepIndex s) =
            ((n : ℝ)⁻¹ * (stepWeight s * h (Real.toNNReal (harmonicTime n - s)))) * D m :=
        (ae_stepIndex_eq_on_uIoc_succ m).mono fun s hs hmem ↦ by rw [hs hmem]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
  exact hrec n

end MartingaleMarginalHelpers

end Papers.arxiv_2304_01384
