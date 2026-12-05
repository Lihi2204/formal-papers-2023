module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaila Baldé, "The oracle property of the
   generalized outcome adaptive lasso", arXiv:2310.00250, https://arxiv.org/abs/2310.00250v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00250.AsymptoticNormality

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.InfinitePi

/-!
# Generalized Outcome-Adaptive Lasso: Variable Selection Consistency and Full Oracle Property

Formalizes Part 1 (consistency in variable selection) and the complete Theorem 1 of Ismaila
Baldé, *"The oracle property of the generalized outcome
adaptive lasso"*, `arXiv:2310.00250v1` (Section 2, lines 145–167 and 249–321):

1. **High-probability inactive adaptive penalty domination**: under regularity conditions
   (C.1)–(C.3) ($\gamma > 1$, $\lambda_{1,n} n^{\gamma/2 - 1} \to +\infty$) and outcome OLS
   regularity, for every inactive covariate $j \in \mathcal{A}^c = \mathcal{I} \cup \mathcal{S}$
   ($\beta^*_j = 0$), $\sum_{i=1}^n |X_{ij}| < \lambda_{1,n} \hat{w}_{n,j}$ holds with probability
   tending to $1$.
2. **Consistency in variable selection (Theorem 1, Part 1)**: combining inactive penalty domination
   with the deterministic active-inactive penalized likelihood inequality
   (`eq_goalActiveEmbed_goalActiveProj_of_isGoalMinimizer`), any sequence of global GOAL minimizers
   $\hat{\alpha}_n$ satisfies
   $\lim_{n \to \infty} P\{\forall j \in \mathcal{A}^c,\; \hat{\alpha}_{n,j} = 0\} = 1$.
3. **Full oracle property of GOAL (Theorem 1, Parts 1 and 2)**: under (C.1)–(C.4), $\hat{\alpha}_n$
   simultaneously achieves variable selection consistency on $\mathcal{A}^c$ and oracle asymptotic
   normality $\sqrt{n}(\hat{\alpha}_{n,\mathcal{A}} - \alpha^*_{\mathcal{A}}) \xrightarrow{d}
   \mathcal{N}(0, \mathbf{F}_{11}^{-1})$ on $\mathcal{A} = \mathcal{C} \cup \mathcal{P}$.
4. **Measurable unique minimizer construction and joint non-vacuity witness**: constructs a
   measurable unique global minimizer sequence whenever $\lambda_{2,n} > 0$, and exhibits an
   explicit two-covariate Gaussian-logistic causal model jointly satisfying all hypotheses of
   `theorem_oracle_property_goal`.

## Main declarations

- `Papers.arxiv_2310_00250.\
    tendsto_measureReal_sum_abs_streamDesignMatrix_lt_mul_goalAdaptiveWeights`
- `Papers.arxiv_2310_00250.tendsto_measureReal_not_forall_inactive_dom`
- `Papers.arxiv_2310_00250.tendsto_measureReal_goalMinimizer_inactive_ne_zero`,
  `Papers.arxiv_2310_00250.tendsto_measureReal_goalMinimizer_inactive_eq_zero`.
- `Papers.arxiv_2310_00250.theorem_oracle_property_goal`.
- `Papers.arxiv_2310_00250.exists_measurable_unique_isGoalMinimizer`,
  `Papers.arxiv_2310_00250.exists_goal_oracle_property_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.00250v1`):
- Section 2 (, Theorem 1 , lines 145–167): full
  statement of Theorem 1 under regularity conditions (C.1)–(C.4).
- Section 2 (, lines 249–321, Eqs.  and ): variable
  selection consistency proof comparing
  $\tilde{\ell}_n(\alpha_{\mathcal{A}}, \alpha_{\mathcal{A}^c})$ against
  $\tilde{\ell}_n(\hat{\alpha}_{\mathcal{A}}, 0)$.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_00250

/-! ### 1. High-Probability Inactive Penalty Domination and Selection Consistency -/

section SelectionConsistency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p₀ p : ℕ}

/-- **Single-coordinate inactive adaptive penalty domination in probability**:
for any inactive covariate `j` (`β_star j = 0`) with positive outcome OLS asymptotic variance, if
`0 < γ` and `lam₁ n * (n : ℝ) ^ (γ / 2 - 1) → +∞`, then the event where
`lam₁ n * w_hat n j ≤ ∑ i, |X i j|` has probability tending to `0` as `n → ∞`. -/
theorem tendsto_measureReal_sum_abs_streamDesignMatrix_lt_mul_goalAdaptiveWeights
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {j : Fin p} {γ : ℝ} {lam₁ : ℕ → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hLpScore_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hβ_inact : β_star j = 0)
    (hvar_out : 0 < ((designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹ *
      olsScoreCovMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
        (fun o ↦ Option.casesOn o β_A_star β_star) *
      (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹)
      (some j) (some j))
    (hγ : 0 < γ)
    (hlam₁_div : Tendsto (fun n : ℕ ↦ lam₁ n * (n : ℝ) ^ (γ / 2 - 1)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) j ≤
      ∑ i : Fin n, |streamDesignMatrix X n ω i j|}) atTop (𝓝 0) := by
  let μ_abs : ℝ := ∫ ω, |X 0 ω j| ∂P
  let M : ℝ := μ_abs + 1
  have hX_meas : AEMeasurable (fun ω ↦ X 0 ω j) P :=
    (measurable_pi_apply j).comp_aemeasurable
      (measurable_fst.comp_aemeasurable (hident 0).aemeasurable_fst)
  have hX_int : Integrable (fun ω ↦ |X 0 ω j|) P :=
    ((hLp_out (some j)).integrable one_le_two).norm.congr
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hindep_abs : Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ |X i₁ ω j|) (fun ω ↦ |X i₂ ω j|) P := by
    intro i₁ i₂ hne
    have hφ : Measurable (fun t : (Fin p → ℝ) × ℝ × ℝ ↦ |t.1 j|) :=
      continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
    exact (hindep.indepFun hne).comp hφ hφ
  have hident_abs : ∀ i, IdentDistrib (fun ω ↦ |X i ω j|) (fun ω ↦ |X 0 ω j|) P P := by
    intro i
    have hφ : Measurable (fun t : (Fin p → ℝ) × ℝ × ℝ ↦ |t.1 j|) :=
      continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
    exact (hident i).comp hφ
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|)
      atTop (𝓝 μ_abs) := by
    filter_upwards [strong_law_ae_real (fun i ω ↦ |X i ω j|) hX_int hindep_abs hident_abs]
      with ω hω
    refine hω.congr fun n ↦ ?_
    simp only [div_eq_inv_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ |X i ω j|) n]
  have hae_m : ∀ n : ℕ, AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|) P := by
    intro n
    refine AEMeasurable.const_mul ?_ _
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply j).comp_aemeasurable
        (measurable_fst.comp_aemeasurable (hident i).aemeasurable_fst)).norm.congr
        (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hmean_prob : Tendsto (fun n : ℕ ↦ P.real
      {ω | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|}) atTop (𝓝 0) := by
    have hdist : Tendsto (fun n : ℕ ↦ P.real
        {ω | 1 ≤ dist ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|) μ_abs}) atTop (𝓝 0) := by
      have htm := tendstoInMeasure_of_tendsto_ae
        (fun n ↦ (hae_m n).aestronglyMeasurable) hslln 1 zero_lt_one
      have hconv : Tendsto (fun n : ℕ ↦
          (P {ω | 1 ≤ edist ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|) μ_abs}).toReal)
          atTop (𝓝 0) := by
        simpa [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal (by simp)).comp htm
      refine hconv.congr fun n ↦ ?_
      simp only [Measure.real, edist_dist]
      congr 2; ext ω
      simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, M] at hω ⊢
    exact (le_sub_iff_add_le'.mpr hω).trans (le_abs_self _)
  let Z_out : ℕ → Ω → Option (Fin p) → ℝ := fun i ω ↦ goalOutcomeDesignRow (A i ω) (X i ω)
  let θ_out : Option (Fin p) → ℝ := fun o ↦ Option.casesOn o β_A_star β_star
  let Φ_ZY : (Fin p → ℝ) × ℝ × ℝ → (Option (Fin p) → ℝ) × ℝ :=
    fun t ↦ (goalOutcomeDesignRow t.2.1 t.1, t.2.2)
  have hΦ_ZY : Measurable Φ_ZY := by
    refine (Measurable.of_eval fun o ↦ ?_).prodMk measurable_snd.snd
    cases o with
    | none => exact measurable_snd.fst
    | some c => exact (measurable_pi_apply c).comp measurable_fst
  have hindep_ZY : iIndepFun (fun i ω ↦ (Z_out i ω, Y i ω)) P :=
    hindep.comp (fun _ ↦ Φ_ZY) (fun _ ↦ hΦ_ZY)
  have hident_ZY : ∀ i,
      IdentDistrib (fun ω ↦ (Z_out i ω, Y i ω)) (fun ω ↦ (Z_out 0 ω, Y 0 ω)) P P :=
    fun i ↦ (hident i).comp hΦ_ZY
  have hw_prob : Tendsto (fun n : ℕ ↦ P.real
      {ω | (lam₁ n / (n : ℝ) ^ (1 : ℝ)) *
        |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ) ≤ M}) atTop (𝓝 0) :=
    tendsto_measureReal_mul_abs_streamOlsEstimate_rpow_neg_le hindep_ZY hident_ZY hΓ_out hLp_out
      hLpScore_out horth_out (j := some j) hβ_inact hvar_out hγ hlam₁_div M
  have hsum : Tendsto (fun n : ℕ ↦ P.real {ω | M ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|} +
      P.real {ω | (lam₁ n / (n : ℝ) ^ (1 : ℝ)) *
        |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ) ≤ M}) atTop (𝓝 0) := by
    simpa only [add_zero] using hmean_prob.add hw_prob
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hboth
  obtain ⟨h1, h2⟩ := hboth
  have hw_eq : goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
      (streamDesignMatrix X n ω) j = |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ) := by
    simp only [goalAdaptiveWeights_def, goalOlsCovariate_def, streamOlsEstimate_def]
    have hdes : streamDesignMatrix Z_out n ω =
        goalOutcomeDesign n (fun i ↦ A i ω) (streamDesignMatrix X n ω) := by
      ext i o; cases o <;> simp [streamDesignMatrix_apply, Z_out, goalOutcomeDesignRow_def]
    rw [hdes, streamResponseVec_def]
  have hsum_eq : (∑ i : Fin n, |streamDesignMatrix X n ω i j|) =
      (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω j|) := by
    simp only [streamDesignMatrix_apply, mul_inv_cancel_left₀ hn_pos.ne']
  have hprod_eq : lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
      (streamDesignMatrix X n ω) j =
      (n : ℝ) * ((lam₁ n / (n : ℝ) ^ (1 : ℝ)) *
        |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ)) := by
    rw [hw_eq, Real.rpow_one, div_eq_mul_inv]
    calc lam₁ n * |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ)
      _ = ((n : ℝ) * (n : ℝ)⁻¹) * (lam₁ n * |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ)) := by
          rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
      _ = (n : ℝ) * (lam₁ n * (n : ℝ)⁻¹ * |streamOlsEstimate Z_out Y n ω (some j)| ^ (-γ)) := by
          ring
  rw [hprod_eq, hsum_eq] at hω
  exact not_lt_of_ge hω (mul_lt_mul_of_pos_left (h1.trans h2) hn_pos)

/-- **Joint inactive-coordinate adaptive penalty domination in probability**:
with probability tending to `1` as `n → ∞`, every inactive covariate `j` (`p₀ ≤ j.1`) satisfies
`∑ i, |X i j| < lam₁ n * w_hat n j`. -/
theorem tendsto_measureReal_not_forall_inactive_dom (_hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ : ℕ → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hLpScore_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hβ_inact : ∀ j : Fin p, p₀ ≤ j.1 → β_star j = 0)
    (hvar_out : ∀ j : Fin p, p₀ ≤ j.1 →
      0 < ((designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹ *
        olsScoreCovMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
          (fun o ↦ Option.casesOn o β_A_star β_star) *
        (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹)
        (some j) (some j))
    (hγ : 0 < γ)
    (hlam₁_div : Tendsto (fun n : ℕ ↦ lam₁ n * (n : ℝ) ^ (γ / 2 - 1)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
      (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
        lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
          (streamDesignMatrix X n ω) j}) atTop (𝓝 0) := by
  let Sc : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ p₀ ≤ j.1
  have hcoord : ∀ j ∈ Sc, Tendsto (fun n : ℕ ↦ P.real {ω |
      lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) j ≤
      ∑ i : Fin n, |streamDesignMatrix X n ω i j|}) atTop (𝓝 0) := fun j hj ↦
    tendsto_measureReal_sum_abs_streamDesignMatrix_lt_mul_goalAdaptiveWeights hindep hident hΓ_out
      hLp_out hLpScore_out horth_out (hβ_inact j (Finset.mem_filter.mp hj).2)
      (hvar_out j (Finset.mem_filter.mp hj).2) hγ hlam₁_div
  have hsum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Sc, P.real {ω |
      lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) j ≤
      ∑ i : Fin n, |streamDesignMatrix X n ω i j|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Sc hcoord
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  have hunion : P.real (⋃ j ∈ Sc, {ω |
      lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) j ≤
      ∑ i : Fin n, |streamDesignMatrix X n ω i j|}) ≤
      ∑ j ∈ Sc, P.real {ω |
      lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) j ≤
      ∑ i : Fin n, |streamDesignMatrix X n ω i j|} := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le Sc _)
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)).trans hunion
  simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hω
  obtain ⟨j, hj, hle⟩ := hω
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hle⟩

/-- **Theorem 1(1) Variable Selection Consistency (complement-event form)**:
any sequence of global GOAL minimizers `α_hat n` satisfies
`P {ω | ∃ j : Fin p, p₀ ≤ j.1 ∧ (α_hat n ω).ofLp j ≠ 0} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_goalMinimizer_inactive_ne_zero (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ lam₂ : ℕ → ℝ}
    {α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hA_bin : ∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hLpScore_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hβ_inact : ∀ j : Fin p, p₀ ≤ j.1 → β_star j = 0)
    (hvar_out : ∀ j : Fin p, p₀ ≤ j.1 →
      0 < ((designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹ *
        olsScoreCovMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
          (fun o ↦ Option.casesOn o β_A_star β_star) *
        (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹)
        (some j) (some j))
    (hγ : 0 < γ)
    (hlam₁_div : Tendsto (fun n : ℕ ↦ lam₁ n * (n : ℝ) ^ (γ / 2 - 1)) atTop atTop)
    (hlam₂_nn : ∀ n, 0 ≤ lam₂ n)
    (hα_min : ∃ E_min : ℕ → Set Ω,
      Tendsto (fun n : ℕ ↦ P.real (E_min n)ᶜ) atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ ω ∈ E_min n, IsGoalMinimizer n (fun i ↦ A i ω) (streamDesignMatrix X n ω)
          (lam₁ n) (lam₂ n)
          (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
          (α_hat n ω)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ j : Fin p, p₀ ≤ j.1 ∧ (α_hat n ω).ofLp j ≠ 0})
      atTop (𝓝 0) := by
  have hA_all : ∀ᵐ ω ∂P, ∀ i : ℕ, A i ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    have hAi : ∀ᵐ ω ∂P, A i ω = 0 ∨ A i ω = 1 := by
      have hAi_id : IdentDistrib (A i) (A 0) P P :=
        (hident i).comp (measurable_fst.comp measurable_snd)
      have hs_bin : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
        (measurableSet_singleton 0).union (measurableSet_singleton 1)
      exact (ae_map_iff hAi_id.aemeasurable_fst hs_bin).mp
        (hAi_id.map_eq.symm ▸ (ae_map_iff hAi_id.aemeasurable_snd hs_bin).mpr hA_bin)
    filter_upwards [hAi] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hnull : P {ω | ¬ ∀ i : ℕ, A i ω ∈ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hA_all
  have hdom_prob := tendsto_measureReal_not_forall_inactive_dom hp₀ hindep hident hΓ_out hLp_out
    hLpScore_out horth_out hβ_inact hvar_out hγ hlam₁_div
  obtain ⟨E_min, hE_min_prob, hE_min⟩ := hα_min
  have hsum : Tendsto (fun n : ℕ ↦ P.real (E_min n)ᶜ + P.real {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
      (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
        lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
          (streamDesignMatrix X n ω) j}) atTop (𝓝 0) := by
    simpa only [add_zero] using hE_min_prob.add hdom_prob
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  let B₀ : Set Ω := {ω | ¬ ∀ i : ℕ, A i ω ∈ Set.Icc (0 : ℝ) 1}
  let B₁ : Set Ω := (E_min n)ᶜ
  let B₂ : Set Ω := {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
    (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
      lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω) j}
  have hsub : {ω | ∃ j : Fin p, p₀ ≤ j.1 ∧ (α_hat n ω).ofLp j ≠ 0} ⊆ B₀ ∪ (B₁ ∪ B₂) := by
    intro ω hω
    by_cases h0 : ω ∈ B₀
    · exact Or.inl h0
    · refine Or.inr ?_
      by_cases h1 : ω ∈ B₁
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        have hA_n : ∀ i : Fin n, A i.1 ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
          not_not.mp h0 i.1
        have hdet := eq_goalActiveEmbed_goalActiveProj_of_isGoalMinimizer hA_n hp₀
          (streamDesignMatrix X n ω) (hlam₂_nn n) (not_not.mp h2)
          (hE_min n ω (not_not.mp h1))
        obtain ⟨j, hj, hne⟩ := hω
        exact hne (hdet.1 j hj)
  have hB₀_real : P.real B₀ = 0 := by
    dsimp only [B₀]; rw [measureReal_def, hnull, ENNReal.toReal_zero]
  calc P.real {ω | ∃ j : Fin p, p₀ ≤ j.1 ∧ (α_hat n ω).ofLp j ≠ 0}
    _ ≤ P.real (B₀ ∪ (B₁ ∪ B₂)) := measureReal_mono hsub
    _ ≤ P.real B₀ + P.real (B₁ ∪ B₂) := measureReal_union_le _ _
    _ ≤ P.real B₀ + (P.real B₁ + P.real B₂) := add_le_add_right (measureReal_union_le _ _) _
    _ = P.real B₁ + P.real B₂ := by rw [hB₀_real, zero_add]

/-- **Theorem 1(1) Variable Selection Consistency**:
under regularity conditions (C.1)–(C.3) ($\gamma > 1$, $\lambda_{1,n} n^{\gamma/2 - 1} \to +\infty$)
and outcome OLS regularity, the generalized outcome-adaptive lasso estimator `α_hat n` sets all
inactive coordinates `j ∈ ℐ ∪ 𝒮` (`p₀ ≤ j.1`) to zero with probability tending to `1`:
`lim_{n → ∞} P {ω | ∀ j : Fin p, p₀ ≤ j.1 → (α_hat n ω).ofLp j = 0} = 1`. -/
theorem tendsto_measureReal_goalMinimizer_inactive_eq_zero (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ lam₂ : ℕ → ℝ}
    {α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hA_bin : ∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hLpScore_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hβ_inact : ∀ j : Fin p, p₀ ≤ j.1 → β_star j = 0)
    (hvar_out : ∀ j : Fin p, p₀ ≤ j.1 →
      0 < ((designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹ *
        olsScoreCovMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
          (fun o ↦ Option.casesOn o β_A_star β_star) *
        (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹)
        (some j) (some j))
    (hγ : 0 < γ)
    (hlam₁_div : Tendsto (fun n : ℕ ↦ lam₁ n * (n : ℝ) ^ (γ / 2 - 1)) atTop atTop)
    (hlam₂_nn : ∀ n, 0 ≤ lam₂ n)
    (hα_meas : ∀ n, AEMeasurable (α_hat n) P)
    (hα_min : ∃ E_min : ℕ → Set Ω,
      Tendsto (fun n : ℕ ↦ P.real (E_min n)ᶜ) atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ ω ∈ E_min n, IsGoalMinimizer n (fun i ↦ A i ω) (streamDesignMatrix X n ω)
          (lam₁ n) (lam₂ n)
          (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
          (α_hat n ω)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ j : Fin p, p₀ ≤ j.1 → (α_hat n ω).ofLp j = 0})
      atTop (𝓝 1) := by
  have hcompl := tendsto_measureReal_goalMinimizer_inactive_ne_zero hp₀ hindep hident hA_bin hΓ_out
    hLp_out hLpScore_out horth_out hβ_inact hvar_out hγ hlam₁_div hlam₂_nn hα_min
  have hcongr : (fun n : ℕ ↦ P.real {ω | ∀ j : Fin p, p₀ ≤ j.1 → (α_hat n ω).ofLp j = 0}) =
      fun n : ℕ ↦ 1 - P.real {ω | ∃ j : Fin p, p₀ ≤ j.1 ∧ (α_hat n ω).ofLp j ≠ 0} := by
    ext n
    let S : Set Ω := {ω | ∀ j : Fin p, p₀ ≤ j.1 → (α_hat n ω).ofLp j = 0}
    have hS_null : NullMeasurableSet S P := by
      let Sc : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ p₀ ≤ j.1
      have hS_eq : S = ⋂ j ∈ (Sc : Set (Fin p)),
          α_hat n ⁻¹' ((fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j) ⁻¹' {(0 : ℝ)}) := by
        ext ω; simp [S, Sc]
      rw [hS_eq]
      refine NullMeasurableSet.biInter Sc.countable_toSet fun j _ ↦ ?_
      have hofLp_meas : AEMeasurable (fun ω ↦ (α_hat n ω).ofLp j) P :=
        (continuous_apply j).measurable.comp_aemeasurable
          ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp_aemeasurable (hα_meas n))
      exact hofLp_meas.nullMeasurable (measurableSet_singleton (0 : ℝ))
    have hcompl_eq : Sᶜ = {ω | ∃ j : Fin p, p₀ ≤ j.1 ∧ (α_hat n ω).ofLp j ≠ 0} := by
      ext ω; simp [S]
    have h1 := probReal_compl_eq_one_sub₀ hS_null
    rw [hcompl_eq] at h1
    linarith
  rw [hcongr]
  simpa only [sub_zero] using tendsto_const_nhds.sub hcompl

end SelectionConsistency

/-! ### 2. Complete Oracle Property of GOAL (Theorem 1) -/

section CompleteOracleProperty

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p₀ p : ℕ}

/-- **Theorem 1 (Oracle Property of the Generalized Outcome-Adaptive Lasso, Baldé 2023)**:
under regularity conditions (C.1)–(C.4):
- **(C.1)** The full propensity Fisher information matrix $\mathbf{F}(\alpha^*)$ is finite and
  positive definite;
- **(C.2)** The logistic cumulant derivatives $\phi'', \phi'''$ admit integrable dominance envelopes
  (satisfied unconditionally via $|\phi''|, |\phi'''| \le 1/4$ and finite third covariate moments
  $X_{0,j} \in L^3(P)$ for $j < p_0$);
- **(C.3)** $\lambda_{1,n} / \sqrt{n} \to 0$ and $\lambda_{1,n} n^{\gamma/2 - 1} \to +\infty$ for
  $\gamma > 1$;
- **(C.4)** $\lambda_{2,n} / \sqrt{n} \to 0$ (with $\lambda_{1,n}, \lambda_{2,n} \ge 0$),

any measurable sequence of global GOAL minimizers $\hat{\alpha}_n$ simultaneously satisfies:
1. **Consistency in variable selection**:
   $\lim_{n \to \infty} P\{\forall j \in \mathcal{I} \cup \mathcal{S},\; \hat{\alpha}_{n,j} = 0\}
   = 1$;
2. **Asymptotic normality**:
   $\sqrt{n}\,(\hat{\alpha}_{n,\mathcal{A}} - \alpha^*_{\mathcal{A}}) \xrightarrow{d}
   \mathcal{N}(0, \mathbf{F}_{11}^{-1})$. -/
theorem theorem_oracle_property_goal {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hp₀ : p₀ ≤ p)
    {X : ℕ → Ω → Fin p → ℝ} {A Y : ℕ → Ω → ℝ}
    {β_A_star : ℝ} {β_star : Fin p → ℝ} {γ : ℝ} {lam₁ lam₂ : ℕ → ℝ}
    {α_star_A : EuclideanSpace ℝ (Fin p₀)}
    {α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z_lim : Ω' → EuclideanSpace ℝ (Fin p₀)}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P)
    (hA_bin : ∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1)
    (hce : P[A 0 | MeasurableSpace.comap
        (fun ω (j : Fin p₀) ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance] =ᵐ[P]
      fun ω ↦ Real.sigmoid (∑ l : Fin p₀, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l))
    (hF : (propensityFisherMatrix P (X 0) (goalActiveEmbed hp₀ α_star_A).ofLp).PosDef)
    (hΓ_out : (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef)
    (hLp_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (hLpScore_out : ∀ k : Option (Fin p),
      MemLp (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 P)
    (horth_out : ∀ k : Option (Fin p),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂P = 0)
    (hX_L3 : ∀ j : Fin p₀, MemLp (fun ω ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) 3 P)
    (hβ_act : ∀ j : Fin p₀, β_star ⟨j.1, j.2.trans_le hp₀⟩ ≠ 0)
    (hβ_inact : ∀ j : Fin p, p₀ ≤ j.1 → β_star j = 0)
    (hvar_out : ∀ j : Fin p, p₀ ≤ j.1 →
      0 < ((designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹ *
        olsScoreCovMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
          (fun o ↦ Option.casesOn o β_A_star β_star) *
        (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹)
        (some j) (some j))
    (hγ : 1 < γ)
    (hlam₁_nn : ∀ n, 0 ≤ lam₁ n) (hlam₂_nn : ∀ n, 0 ≤ lam₂ n)
    (hlam₁_rate : Tendsto (fun n : ℕ ↦ lam₁ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hlam₁_div : Tendsto (fun n : ℕ ↦ lam₁ n * (n : ℝ) ^ (γ / 2 - 1)) atTop atTop)
    (hlam₂_rate : Tendsto (fun n : ℕ ↦ lam₂ n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hα_meas : ∀ n, AEMeasurable (α_hat n) P)
    (hα_min : ∃ E_min : ℕ → Set Ω,
      Tendsto (fun n : ℕ ↦ P.real (E_min n)ᶜ) atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ ω ∈ E_min n, IsGoalMinimizer n (fun i ↦ A i ω) (streamDesignMatrix X n ω)
          (lam₁ n) (lam₂ n)
          (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
          (α_hat n ω))
    (hZ_lim : HasLaw Z_lim (multivariateGaussian 0
      (propensityFisherBlock11 hp₀ P (X 0) (goalActiveEmbed hp₀ α_star_A).ofLp)⁻¹) P') :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ j : Fin p, p₀ ≤ j.1 → (α_hat n ω).ofLp j = 0})
        atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (goalActiveProj hp₀ (α_hat n ω) - α_star_A))
        atTop Z_lim (fun _ ↦ P) P' := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hsel := tendsto_measureReal_goalMinimizer_inactive_eq_zero hp₀ hindep hident hA_bin hΓ_out
    hLp_out hLpScore_out horth_out hβ_inact hvar_out hγ_pos hlam₁_div hlam₂_nn hα_meas hα_min
  have hzero_embed : ∀ j : Fin p, p₀ ≤ j.1 → (goalActiveEmbed hp₀ α_star_A).ofLp j = 0 := by
    intro j hj; simp [goalActiveEmbed_apply, not_lt.mpr hj]
  have hF11_eq : parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp =
      propensityFisherBlock11 hp₀ P (X 0) (goalActiveEmbed hp₀ α_star_A).ofLp := by
    have hproj : (fun j : Fin p₀ ↦ (goalActiveEmbed hp₀ α_star_A).ofLp ⟨j.1, j.2.trans_le hp₀⟩) =
        α_star_A.ofLp := by
      ext j
      exact congrFun (congrArg WithLp.ofLp (goalActiveProj_goalActiveEmbed hp₀ α_star_A)) j
    rw [← hproj]
    exact parsimoniousFisherMatrix_eq_propensityFisherBlock11 hp₀ P (X 0) hzero_embed
  have hF11_pos : (parsimoniousFisherMatrix hp₀ P (X 0) α_star_A.ofLp).PosDef :=
    hF11_eq ▸ propensityFisherBlock11_posDef_of_posDef hp₀ hF
  have hint_out : ∀ k : Option (Fin p),
      Integrable (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) P :=
    fun k ↦ (hLpScore_out k).integrable one_le_two
  have hA_all : ∀ᵐ ω ∂P, ∀ i : ℕ, A i ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    have hAi : ∀ᵐ ω ∂P, A i ω = 0 ∨ A i ω = 1 := by
      have hAi_id : IdentDistrib (A i) (A 0) P P :=
        (hident i).comp (measurable_fst.comp measurable_snd)
      have hs_bin : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
        (measurableSet_singleton 0).union (measurableSet_singleton 1)
      exact (ae_map_iff hAi_id.aemeasurable_fst hs_bin).mp
        (hAi_id.map_eq.symm ▸ (ae_map_iff hAi_id.aemeasurable_snd hs_bin).mpr hA_bin)
    filter_upwards [hAi] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hnull_A : P {ω | ¬ ∀ i : ℕ, A i ω ∈ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.mp hA_all
  have hdom_prob := tendsto_measureReal_not_forall_inactive_dom hp₀ hindep hident hΓ_out hLp_out
    hLpScore_out horth_out hβ_inact hvar_out hγ_pos hlam₁_div
  obtain ⟨E_min, hE_min_prob, hE_min⟩ := hα_min
  let B₀ : Set Ω := {ω | ¬ ∀ i : ℕ, A i ω ∈ Set.Icc (0 : ℝ) 1}
  let E_act : ℕ → Set Ω := fun n ↦
    B₀ᶜ ∩ E_min n ∩ {ω | ∀ j : Fin p, p₀ ≤ j.1 →
      (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
        lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
          (streamDesignMatrix X n ω) j}
  have hact_min : ∃ E_ev : ℕ → Set Ω,
      Tendsto (fun n ↦ P.real (E_ev n)ᶜ) atTop (𝓝 0) ∧
        ∀ n, ∀ ω ∈ E_ev n, IsMinOn (fun u : EuclideanSpace ℝ (Fin p₀) ↦
          goalObjective n (fun i ↦ A i ω) (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
            (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
            (goalActiveEmbed hp₀ u)) Set.univ (goalActiveProj hp₀ (α_hat n ω)) := by
    refine ⟨E_act, ?_, fun n ω hω ↦ ?_⟩
    · have hsum : Tendsto (fun n : ℕ ↦ P.real (E_min n)ᶜ + P.real {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
          (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
            lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
              (streamDesignMatrix X n ω) j}) atTop (𝓝 0) := by
        simpa only [add_zero] using hE_min_prob.add hdom_prob
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
      have hcompl_sub : (E_act n)ᶜ ⊆ B₀ ∪ ((E_min n)ᶜ ∪ {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
          (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
            lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
              (streamDesignMatrix X n ω) j}) := by
        intro ω hω
        by_cases h0 : ω ∈ B₀
        · exact Or.inl h0
        · refine Or.inr ?_
          by_cases h1 : ω ∈ (E_min n)ᶜ
          · exact Or.inl h1
          · refine Or.inr ?_
            intro h2
            exact hω ⟨⟨h0, not_not.mp h1⟩, h2⟩
      have hB₀_real : P.real B₀ = 0 := by
        dsimp only [B₀]; rw [measureReal_def, hnull_A, ENNReal.toReal_zero]
      have hu1 := measureReal_mono hcompl_sub (μ := P)
      have hu2 := measureReal_union_le B₀ ((E_min n)ᶜ ∪ {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
        (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
          lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
            (streamDesignMatrix X n ω) j}) (μ := P)
      have hu3 := measureReal_union_le (E_min n)ᶜ {ω | ¬ ∀ j : Fin p, p₀ ≤ j.1 →
        (∑ i : Fin n, |streamDesignMatrix X n ω i j|) <
          lam₁ n * goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
            (streamDesignMatrix X n ω) j} (μ := P)
      linarith
    · have hA_n : ∀ i : Fin n, A i.1 ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ not_not.mp hω.1.1 i.1
      exact (eq_goalActiveEmbed_goalActiveProj_of_isGoalMinimizer hA_n hp₀
        (streamDesignMatrix X n ω) (hlam₂_nn n) hω.2 (hE_min n ω hω.1.2)).2.2
  have hproj_meas : ∀ n, AEMeasurable (fun ω ↦ goalActiveProj hp₀ (α_hat n ω)) P :=
    fun n ↦ (goalActiveProjCLM hp₀).measurable.comp_aemeasurable (hα_meas n)
  have hclt := tendstoInDistribution_oracleActiveGoal hp₀ hindep hident hA_bin hce hF11_pos
    hΓ_out hLp_out hint_out horth_out hX_L3 hβ_act hlam₁_nn hlam₂_nn hlam₁_rate hlam₂_rate
    hproj_meas hact_min (hF11_eq ▸ hZ_lim)
  exact ⟨hsel, hclt⟩

end CompleteOracleProperty

/-! ### 3. Measurable Unique Minimizer Construction and Intended-Domain Non-Vacuity Witness -/

section MeasurableSelectionAndWitness

/-- **Measurable unique global GOAL minimizer (`0 < lam₂`)**:
given measurable sample streams `X`, `A`, `Y` and `0 ≤ lam₁`, `0 < lam₂`, `0 ≤ w j`, there exists a
Borel measurable map `α_hat : Ω → EuclideanSpace ℝ (Fin p)` such that `α_hat ω` is the unique
global minimizer of `goalObjective` for every `ω : Ω`. -/
theorem exists_measurable_unique_isGoalMinimizer {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (n : ℕ)
    {a : Ω → Fin n → ℝ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {lam₁ lam₂ : ℝ}
    {w : Ω → Fin p → ℝ}
    (ha_meas : ∀ i : Fin n, Measurable fun ω ↦ a ω i)
    (hX_meas : ∀ i : Fin n, ∀ j : Fin p, Measurable fun ω ↦ X ω i j)
    (hw_meas : ∀ j : Fin p, Measurable fun ω ↦ w ω j)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) (hw_nn : ∀ ω j, 0 ≤ w ω j) :
    ∃ α_hat : Ω → EuclideanSpace ℝ (Fin p),
      Measurable α_hat ∧
        ∀ ω, IsGoalMinimizer n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω) := by
  let q : ℕ → EuclideanSpace ℝ (Fin p) :=
    TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin p))
  have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq _
  have huniq : ∀ ω, ∃! α : EuclideanSpace ℝ (Fin p),
      IsGoalMinimizer n (a ω) (X ω) lam₁ lam₂ (w ω) α :=
    fun ω ↦ existsUnique_isGoalMinimizer n (a ω) (X ω) hlam₁ hlam₂ (hw_nn ω)
  let α_hat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ (huniq ω).choose
  have hα_min : ∀ ω, IsGoalMinimizer n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω) :=
    fun ω ↦ (huniq ω).choose_spec.1
  have hα_uniq : ∀ ω β, IsGoalMinimizer n (a ω) (X ω) lam₁ lam₂ (w ω) β → β = α_hat ω :=
    fun ω β hβ ↦ (huniq ω).choose_spec.2 β hβ
  have hobj_meas : ∀ v : EuclideanSpace ℝ (Fin p),
      Measurable fun ω ↦ goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) v := by
    intro v
    simp only [goalObjective_def, propensityNegLogLik_def, logisticCumulant_def, dotProduct]
    refine ((Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_).add
      ((Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (hw_meas j).mul measurable_const).const_mul _)).add measurable_const
    have hdot : Measurable fun ω ↦ ∑ j : Fin p, X ω i j * v.ofLp j :=
      Finset.measurable_fun_sum Finset.univ fun j _ ↦ (hX_meas i j).mul measurable_const
    exact ((ha_meas i).neg.mul hdot).add
      (Real.measurable_log.comp (measurable_const.add (Real.measurable_exp.comp hdot)))
  let idx : ℕ → Ω → ℕ := fun k ω ↦ Nat.rec 0
    (fun m best ↦ if goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q (m + 1)) <
      goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q best) then m + 1 else best) k
  have hidx_meas : ∀ k, Measurable (idx k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      refine Measurable.ite ?_ measurable_const ih
      have hlt_set : {ω | goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q (k + 1)) <
          goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q (idx k ω))} =
          ⋃ m ∈ Finset.range (k + 1),
            ({ω | idx k ω = m} ∩ {ω | goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q (k + 1)) <
              goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q m)}) := by
        have hidx_le : ∀ (m : ℕ) (ω : Ω), idx m ω ≤ m := by
          intro m ω; induction m with
          | zero => exact le_rfl
          | succ r ihr =>
            dsimp [idx]; split_ifs
            · exact le_rfl
            · exact Nat.le_succ_of_le ihr
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
          exists_prop]
        refine ⟨fun h ↦ ⟨idx k ω, Nat.lt_succ_of_le (hidx_le k ω), rfl, h⟩, ?_⟩
        rintro ⟨m, _, rfl, h⟩; exact h
      rw [hlt_set]
      refine MeasurableSet.biUnion (Finset.range (k + 1)).countable_toSet fun m _ ↦
        (ih (measurableSet_singleton m)).inter (measurableSet_lt (hobj_meas _) (hobj_meas _))
  let approx : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun k ω ↦ q (idx k ω)
  have happrox_meas : ∀ k, Measurable (approx k) := fun k ↦
    (Measurable.of_discrete (f := q)).comp (hidx_meas k)
  have happrox_le : ∀ (ω : Ω) (k m : ℕ), m ≤ k →
      goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (approx k ω) ≤
        goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (q m) := by
    intro ω k
    induction k with
    | zero => intro m hm; obtain rfl := Nat.eq_zero_of_le_zero hm; exact le_rfl
    | succ k ih =>
      intro m hm
      dsimp [approx, idx]; split_ifs with hlt
      · rcases Nat.of_le_succ hm with hmk | rfl
        · exact hlt.le.trans (ih m hmk)
        · exact le_rfl
      · rcases Nat.of_le_succ hm with hmk | rfl
        · exact ih m hmk
        · exact not_lt.mp hlt
  by_cases hp_empty : IsEmpty (Fin p)
  · refine ⟨approx 0, happrox_meas 0, fun ω ↦ ?_⟩
    have heq0 : approx 0 ω = α_hat ω := Subsingleton.elim _ _
    rw [heq0]
    exact hα_min ω
  obtain ⟨j_ne⟩ := not_isEmpty_iff.mp hp_empty
  have happrox_tendsto : ∀ ω, Tendsto (fun k ↦ approx k ω) atTop (𝓝 (α_hat ω)) := by
    intro ω
    have hcont := continuous_goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω)
    have hval_tendsto : Tendsto (fun k ↦ goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (approx k ω))
        atTop (𝓝 (goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω))) := by
      refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun k ↦
          hc.trans_le (hα_min ω (Set.mem_univ _)), fun c hc ↦ ?_⟩
      obtain ⟨m, hm_mem⟩ := hq_dense.exists_mem_open (isOpen_lt hcont continuous_const)
        ⟨α_hat ω, hc⟩
      filter_upwards [eventually_ge_atTop m] with k hk
      exact (happrox_le ω k m hk).trans_lt hm_mem
    let R : ℝ := ‖α_hat ω‖ + 1
    have hR_pos : 0 < R := by positivity
    have hball_ev : ∀ᶠ k in atTop,
        approx k ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
      have hsphere : IsCompact (Metric.sphere (α_hat ω) 1) :=
        isCompact_sphere (α_hat ω) 1
      have hsphere_ne : (Metric.sphere (α_hat ω) 1).Nonempty := by
        refine ⟨α_hat ω + WithLp.toLp 2 (Pi.single j_ne (1 : ℝ) : Fin p → ℝ), ?_⟩
        rw [Metric.mem_sphere, dist_self_add_left, PiLp.norm_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        have hsum_sq :
            ∑ x : Fin p, ((WithLp.toLp 2 (Pi.single j_ne (1 : ℝ) : Fin p → ℝ)).ofLp x) ^ 2 = 1 := by
          rw [Finset.sum_eq_single j_ne]
          · simp
          · intro b _ hb; simp [hb]
          · intro hmem; exact (hmem (Finset.mem_univ j_ne)).elim
        rw [hsum_sq, Real.sqrt_one]
      obtain ⟨b_min, hb_mem, hb_min⟩ := hsphere.exists_isMinOn hsphere_ne hcont.continuousOn
      have hstrict : goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω) <
          goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) b_min := by
        refine lt_of_le_of_ne (hα_min ω (Set.mem_univ _)) fun heq ↦ ?_
        have hbeq : b_min = α_hat ω := hα_uniq ω b_min (isMinOn_iff.mpr fun v _ ↦
          heq ▸ hα_min ω (Set.mem_univ v))
        have hnorm_b : ‖b_min - α_hat ω‖ = 1 := by
          simpa [Metric.mem_sphere, dist_eq_norm] using hb_mem
        rw [hbeq, sub_self, norm_zero] at hnorm_b; norm_num at hnorm_b
      let tol : ℝ := (goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) b_min -
        goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω)) / 2
      have htol_pos : 0 < tol := by dsimp [tol]; linarith
      filter_upwards [hval_tendsto.eventually
        (gt_mem_nhds (by linarith : goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω) <
          goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω) + tol))] with k hk
      by_contra hnot
      have hgt : R < ‖approx k ω - 0‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnot
      have hge1 : 1 ≤ ‖approx k ω - α_hat ω‖ := by
        have htri := norm_sub_norm_le (approx k ω) (α_hat ω)
        dsimp [R] at hgt; rw [sub_zero] at hgt; linarith
      have hge := lt_of_convexOn_univ_of_sphere_lt
        (convexOn_univ_goalObjective n (a ω) (X ω) hlam₁ hlam₂.le (hw_nn ω))
        zero_lt_one htol_pos.le (u_star := α_hat ω)
        (fun b hb ↦ by
          have hb_sp : b ∈ Metric.sphere (α_hat ω) 1 := by
            simpa [Metric.mem_sphere, dist_eq_norm] using hb
          have hle := isMinOn_iff.mp hb_min b hb_sp
          dsimp [tol]; linarith) hge1
      linarith
    by_contra hnot_tendsto
    rw [Metric.tendsto_nhds] at hnot_tendsto
    push Not at hnot_tendsto
    obtain ⟨ε, hε, hfreq⟩ := hnot_tendsto
    have hcomp_ann : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R \
        Metric.ball (α_hat ω) ε) :=
      (isCompact_closedBall 0 R).diff Metric.isOpen_ball
    have hann_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R \
        Metric.ball (α_hat ω) ε).Nonempty := by
      obtain ⟨k, hk_far, hk_ball⟩ := (hfreq.and_eventually hball_ev).exists
      exact ⟨approx k ω, hk_ball, by simpa [Metric.mem_ball, not_lt] using hk_far⟩
    obtain ⟨y, hy_mem, hy_min⟩ := hcomp_ann.exists_isMinOn hann_ne hcont.continuousOn
    have hy_strict : goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) (α_hat ω) <
        goalObjective n (a ω) (X ω) lam₁ lam₂ (w ω) y := by
      refine lt_of_le_of_ne (hα_min ω (Set.mem_univ _)) fun heq ↦ ?_
      have hyeq : y = α_hat ω := hα_uniq ω y (isMinOn_iff.mpr fun v _ ↦
        heq ▸ hα_min ω (Set.mem_univ v))
      have hnot_ball : ¬ dist y (α_hat ω) < ε := by simpa [Metric.mem_ball] using hy_mem.2
      rw [hyeq, dist_self] at hnot_ball
      exact hnot_ball hε
    obtain ⟨k, hk_val, hk_far, hk_ball⟩ :=
      ((hval_tendsto.eventually (gt_mem_nhds hy_strict)).and_frequently
        (hfreq.and_eventually hball_ev)).exists
    have hk_ann : approx k ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R \
        Metric.ball (α_hat ω) ε :=
      ⟨hk_ball, by simpa [Metric.mem_ball, not_lt] using hk_far⟩
    linarith [isMinOn_iff.mp hy_min (approx k ω) hk_ann]
  exact ⟨α_hat, measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr happrox_tendsto),
    hα_min⟩

private abbrev GoalWitnessStep := ((Fin 2 → ℝ) × ℝ) × ℝ

private noncomputable def goalWitnessBerLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private instance : IsProbabilityMeasure goalWitnessBerLaw := by
  refine ⟨?_⟩
  simp only [goalWitnessBerLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private noncomputable def goalWitnessSingleLaw : Measure GoalWitnessStep :=
  ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod goalWitnessBerLaw).prod (gaussianReal 0 1)

private instance : IsProbabilityMeasure goalWitnessSingleLaw := by
  dsimp [goalWitnessSingleLaw]; infer_instance

private abbrev GoalWitnessSpace := ℕ → GoalWitnessStep

private noncomputable def goalWitnessMeasure : Measure GoalWitnessSpace :=
  Measure.infinitePi fun _ : ℕ ↦ goalWitnessSingleLaw

private instance : IsProbabilityMeasure goalWitnessMeasure := by
  dsimp [goalWitnessMeasure]; infer_instance

/-- **Concrete intended-domain joint non-vacuity witness for `theorem_oracle_property_goal`**:
on `Fin 2` (`p = 2`, `p₀ = 1`, active confounder/predictor `0` with `β*_0 = 1`, spurious predictor
`1` with `β*_1 = 0`), with i.i.d. standard Gaussian covariates $X_i \sim \mathcal{N}(0, I_2)$,
symmetric Bernoulli treatments $A_i \sim \mathrm{Bernoulli}(1/2)$ ($\alpha^* = 0$), linear Gaussian
outcomes $Y_i = X_{i,0} + \varepsilon_i$, $\gamma = 2 > 1$, and
$\lambda_{1,n} = \lambda_{2,n} = n^{1/4}$,
all hypotheses and both oracle conclusions of `theorem_oracle_property_goal` hold jointly. -/
theorem exists_goal_oracle_property_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Fin 2 → ℝ) (A Y : ℕ → Ω → ℝ)
      (α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      let hp₀ : 1 ≤ 2 := by decide
      let γ : ℝ := 2
      let lam₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
      let lam₂ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
      let α_star_A : EuclideanSpace ℝ (Fin 1) := 0
      iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
        (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) P P) ∧
      (∀ᵐ ω ∂P, A 0 ω = 0 ∨ A 0 ω = 1) ∧
      (propensityFisherMatrix P (X 0) (goalActiveEmbed hp₀ α_star_A).ofLp).PosDef ∧
      (designSecondMomentMatrix P (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef ∧
      (∀ n, AEMeasurable (α_hat n) P) ∧
      (∀ n ω, IsGoalMinimizer n (fun i ↦ A i ω) (streamDesignMatrix X n ω) (lam₁ n) (lam₂ n)
        (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
        (α_hat n ω)) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω | ∀ j : Fin 2, 1 ≤ j.1 → (α_hat n ω).ofLp j = 0})
        atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (goalActiveProj hp₀ (α_hat n ω) - α_star_A))
        atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P)
        (multivariateGaussian 0
          (propensityFisherBlock11 hp₀ P (X 0) (goalActiveEmbed hp₀ α_star_A).ofLp)⁻¹) := by
  let hp₀ : 1 ≤ 2 := by decide
  let β_A_star : ℝ := 0
  let β_star : Fin 2 → ℝ := ![1, 0]
  let γ : ℝ := 2
  let lam₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  let lam₂ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  let α_star_A : EuclideanSpace ℝ (Fin 1) := 0
  let X : ℕ → GoalWitnessSpace → Fin 2 → ℝ := fun i ω ↦ (ω i).1.1
  let A : ℕ → GoalWitnessSpace → ℝ := fun i ω ↦ (ω i).1.2
  let ε : ℕ → GoalWitnessSpace → ℝ := fun i ω ↦ (ω i).2
  let Y : ℕ → GoalWitnessSpace → ℝ := fun i ω ↦ X i ω 0 + ε i ω
  have hmap0 : goalWitnessMeasure.map (fun ω : GoalWitnessSpace ↦ ω 0) = goalWitnessSingleLaw :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ goalWitnessSingleLaw) 0
  have hmap_X0 : goalWitnessMeasure.map (fun ω : GoalWitnessSpace ↦ (ω 0).1.1) =
      Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    have hc : (fun ω : GoalWitnessSpace ↦ (ω 0).1.1) = Prod.fst ∘ (Prod.fst ∘ fun ω ↦ ω 0) := rfl
    rw [hc, ← Measure.map_map measurable_fst (measurable_fst.comp (measurable_pi_apply 0)),
      ← Measure.map_map measurable_fst (measurable_pi_apply 0), hmap0, goalWitnessSingleLaw]
    change (((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod goalWitnessBerLaw).prod
      (gaussianReal 0 1)).fst.fst = _
    rw [Measure.fst_prod, Measure.fst_prod]
  have hmap_A0 : goalWitnessMeasure.map (fun ω : GoalWitnessSpace ↦ (ω 0).1.2) =
      goalWitnessBerLaw := by
    have hc : (fun ω : GoalWitnessSpace ↦ (ω 0).1.2) = Prod.snd ∘ (Prod.fst ∘ fun ω ↦ ω 0) := rfl
    rw [hc, ← Measure.map_map measurable_snd (measurable_fst.comp (measurable_pi_apply 0)),
      ← Measure.map_map measurable_fst (measurable_pi_apply 0), hmap0, goalWitnessSingleLaw]
    change (((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod goalWitnessBerLaw).prod
      (gaussianReal 0 1)).fst.snd = _
    rw [Measure.fst_prod, Measure.snd_prod]
  have hmap_ε0 : goalWitnessMeasure.map (fun ω : GoalWitnessSpace ↦ (ω 0).2) =
      gaussianReal 0 1 := by
    have hc : (fun ω : GoalWitnessSpace ↦ (ω 0).2) = Prod.snd ∘ fun ω ↦ ω 0 := rfl
    rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply 0), hmap0, goalWitnessSingleLaw]
    exact Measure.snd_prod
  have hX0_law (j : Fin 2) :
      HasLaw (fun ω : GoalWitnessSpace ↦ X 0 ω j) (gaussianReal 0 1) goalWitnessMeasure := by
    have hm : Measurable (fun ω : GoalWitnessSpace ↦ (ω 0).1.1) :=
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))
    refine ⟨((measurable_pi_apply j).comp hm).aemeasurable, ?_⟩
    have hc : (fun ω : GoalWitnessSpace ↦ X 0 ω j) =
        (fun x : Fin 2 → ℝ ↦ x j) ∘ fun ω ↦ (ω 0).1.1 := rfl
    rw [hc, ← Measure.map_map (measurable_pi_apply j) hm, hmap_X0, Measure.pi_map_eval]
    simp [measure_univ]
  have hA0_law : HasLaw (A 0) goalWitnessBerLaw goalWitnessMeasure :=
    ⟨(measurable_snd.comp (measurable_fst.comp (measurable_pi_apply 0))).aemeasurable, hmap_A0⟩
  have hε0_law : HasLaw (ε 0) (gaussianReal 0 1) goalWitnessMeasure :=
    ⟨(measurable_snd.comp (measurable_pi_apply 0)).aemeasurable, hmap_ε0⟩
  have hX0_Lp (j : Fin 2) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
      MemLp (fun ω : GoalWitnessSpace ↦ X 0 ω j) q goalWitnessMeasure :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX0_law j).aemeasurable).mp
      ((hX0_law j).map_eq ▸ memLp_id_gaussianReal' q hq)
  have hX0_mean (j : Fin 2) : ∫ ω : GoalWitnessSpace, X 0 ω j ∂goalWitnessMeasure = 0 := by
    have h := integral_map (hX0_law j).aemeasurable
      (aestronglyMeasurable_id (μ := goalWitnessMeasure.map (fun ω ↦ X 0 ω j)))
    dsimp only [id] at h; rw [(hX0_law j).map_eq, integral_id_gaussianReal] at h; exact h.symm
  have hX0_sq (j : Fin 2) : ∫ ω : GoalWitnessSpace, (X 0 ω j) ^ 2 ∂goalWitnessMeasure = 1 := by
    have hvar : Var[fun ω : GoalWitnessSpace ↦ X 0 ω j; goalWitnessMeasure] = 1 := by
      have h := variance_map aemeasurable_id (hX0_law j).aemeasurable
      rw [(hX0_law j).map_eq, variance_id_gaussianReal] at h; simpa using h.symm
    rw [variance_eq_sub (hX0_Lp j 2 (by norm_num)), hX0_mean j] at hvar; norm_num at hvar; linarith
  have hε0_Lp : MemLp (ε 0) 2 goalWitnessMeasure :=
    (memLp_map_measure_iff aestronglyMeasurable_id hε0_law.aemeasurable).mp
      (hε0_law.map_eq ▸ memLp_id_gaussianReal' 2 (by norm_num))
  have hε0_mean : ∫ ω : GoalWitnessSpace, ε 0 ω ∂goalWitnessMeasure = 0 := by
    have h := integral_map hε0_law.aemeasurable
      (aestronglyMeasurable_id (μ := goalWitnessMeasure.map (ε 0)))
    dsimp only [id] at h; rw [hε0_law.map_eq, integral_id_gaussianReal] at h; exact h.symm
  have hε0_sq : ∫ ω : GoalWitnessSpace, (ε 0 ω) ^ 2 ∂goalWitnessMeasure = 1 := by
    have hvar : Var[ε 0; goalWitnessMeasure] = 1 := by
      have h := variance_map aemeasurable_id hε0_law.aemeasurable
      rw [hε0_law.map_eq, variance_id_gaussianReal] at h; simpa using h.symm
    rw [variance_eq_sub hε0_Lp, hε0_mean] at hvar; norm_num at hvar; linarith
  have hA0_bin : ∀ᵐ ω ∂goalWitnessMeasure, A 0 ω = 0 ∨ A 0 ω = 1 := by
    have hber : ∀ᵐ x ∂goalWitnessBerLaw, x = 0 ∨ x = 1 := by
      simp [ae_iff, goalWitnessBerLaw]
    exact (ae_map_iff hA0_law.aemeasurable
      ((measurableSet_singleton 0).union (measurableSet_singleton 1))).mp
      (hA0_law.map_eq.symm ▸ hber)
  have hA0_int : Integrable (A 0) goalWitnessMeasure := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hA0_law.aemeasurable.aestronglyMeasurable ?_
    filter_upwards [hA0_bin] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hA0_Lp : MemLp (A 0) 2 goalWitnessMeasure := by
    refine (memLp_two_iff_integrable_sq hA0_law.aemeasurable.aestronglyMeasurable).mpr ?_
    exact hA0_int.congr (by
      filter_upwards [hA0_bin] with ω hω; rcases hω with h0 | h1 <;> simp [*])
  have hA0_mean : ∫ ω : GoalWitnessSpace, A 0 ω ∂goalWitnessMeasure = 1 / 2 := by
    have h := integral_map hA0_law.aemeasurable
      (aestronglyMeasurable_id (μ := goalWitnessMeasure.map (A 0)))
    dsimp only [id] at h
    rw [hA0_law.map_eq, goalWitnessBerLaw,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac] at h
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at h
    linarith
  have hA0_sq : ∫ ω : GoalWitnessSpace, (A 0 ω) ^ 2 ∂goalWitnessMeasure = 1 / 2 := by
    have heq : (fun ω : GoalWitnessSpace ↦ (A 0 ω) ^ 2) =ᵐ[goalWitnessMeasure] A 0 := by
      filter_upwards [hA0_bin] with ω hω; rcases hω with h0 | h1 <;> simp [*]
    rw [integral_congr_ae heq, hA0_mean]
  have hindep_XA0 : IndepFun (X 0) (A 0) goalWitnessMeasure := by
    have hm1 : Measurable (X 0) :=
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))
    have hm2 : Measurable (A 0) :=
      measurable_snd.comp (measurable_fst.comp (measurable_pi_apply 0))
    refine (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr ?_
    have hc : (fun ω : GoalWitnessSpace ↦ (X 0 ω, A 0 ω)) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
    rw [hc, ← Measure.map_map measurable_fst (measurable_pi_apply 0), hmap0,
      hmap_X0, hmap_A0, goalWitnessSingleLaw]
    exact Measure.fst_prod
  have hindep_XA_ε0 : IndepFun (fun ω : GoalWitnessSpace ↦ (X 0 ω, A 0 ω)) (ε 0)
      goalWitnessMeasure := by
    have hm1 : Measurable (fun ω : GoalWitnessSpace ↦ (X 0 ω, A 0 ω)) :=
      measurable_fst.comp (measurable_pi_apply 0)
    have hm2 : Measurable (ε 0) := measurable_snd.comp (measurable_pi_apply 0)
    refine (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr ?_
    have hc : (fun ω : GoalWitnessSpace ↦ ((X 0 ω, A 0 ω), ε 0 ω)) = fun ω ↦ ω 0 := rfl
    have hmap_XA : goalWitnessMeasure.map (fun ω : GoalWitnessSpace ↦ (X 0 ω, A 0 ω)) =
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod goalWitnessBerLaw := by
      have hc1 : (fun ω : GoalWitnessSpace ↦ (X 0 ω, A 0 ω)) = Prod.fst ∘ fun ω ↦ ω 0 := rfl
      rw [hc1, ← Measure.map_map measurable_fst (measurable_pi_apply 0), hmap0,
        goalWitnessSingleLaw]
      exact Measure.fst_prod
    rw [hc, hmap0, hmap_XA, hmap_ε0, goalWitnessSingleLaw]
  have hindep_X01 : IndepFun (fun ω : GoalWitnessSpace ↦ X 0 ω 0)
      (fun ω : GoalWitnessSpace ↦ X 0 ω 1) goalWitnessMeasure := by
    have hm : Measurable (X 0) :=
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (hX0_law 0).aemeasurable (hX0_law 1).aemeasurable).mpr ?_
    have hp : (fun ω : GoalWitnessSpace ↦ (X 0 ω 0, X 0 ω 1)) =
        (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) ∘ X 0 := rfl
    rw [hp, ← Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hm,
      hmap_X0, (hX0_law 0).map_eq, (hX0_law 1).map_eq]
    have hpi := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable).mp <|
        (iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).indepFun
          (by decide : (0 : Fin 2) ≠ 1)
    simpa [Measure.pi_map_eval, measure_univ] using hpi
  let Ψ_step : GoalWitnessStep → (Fin 2 → ℝ) × ℝ × ℝ :=
    fun s ↦ (s.1.1, s.1.2, s.1.1 0 + s.2)
  have hΨ_step : Measurable Ψ_step :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (((measurable_pi_apply (0 : Fin 2)).comp (measurable_fst.comp measurable_fst)).add
          measurable_snd))
  have hindep_all : iIndepFun (fun i ω ↦ (X i ω, A i ω, Y i ω)) goalWitnessMeasure :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ goalWitnessSingleLaw)).comp (fun _ ↦ Ψ_step) (fun _ ↦ hΨ_step)
  have hident_all : ∀ i, IdentDistrib (fun ω ↦ (X i ω, A i ω, Y i ω))
      (fun ω ↦ (X 0 ω, A 0 ω, Y 0 ω)) goalWitnessMeasure goalWitnessMeasure :=
    fun i ↦ (Measure.identDistrib_eval_infinitePi goalWitnessSingleLaw i 0).comp hΨ_step
  have hce : goalWitnessMeasure[A 0 | MeasurableSpace.comap
      (fun ω (j : Fin 1) ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance] =ᵐ[goalWitnessMeasure]
      fun ω ↦ Real.sigmoid (∑ l : Fin 1, X 0 ω ⟨l.1, l.2.trans_le hp₀⟩ * α_star_A.ofLp l) := by
    have hm_A : MeasurableSpace.comap (A 0) inferInstance ≤ MeasurableSpace.pi :=
      Measurable.comap_le (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply 0)))
    have hm_X1 : MeasurableSpace.comap
        (fun ω (j : Fin 1) ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance ≤
        MeasurableSpace.pi :=
      Measurable.comap_le (Measurable.of_eval fun j ↦
        (measurable_pi_apply _).comp
          (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))))
    have hind_sub : Indep (MeasurableSpace.comap (A 0) inferInstance)
        (MeasurableSpace.comap (fun ω (j : Fin 1) ↦ X 0 ω ⟨j.1, j.2.trans_le hp₀⟩) inferInstance)
        goalWitnessMeasure :=
      hindep_XA0.symm.comp measurable_id (Measurable.of_eval fun j ↦ measurable_pi_apply _)
    have hsm_A : StronglyMeasurable[MeasurableSpace.comap (A 0) inferInstance] (A 0) :=
      (comap_measurable (A 0)).stronglyMeasurable
    have hce_const := condExp_indep_eq hm_A hm_X1 hsm_A hind_sub
    filter_upwards [hce_const] with ω hω
    rw [hω, hA0_mean]
    simp [α_star_A, Real.sigmoid_zero]
  have hF_eq : propensityFisherMatrix goalWitnessMeasure (X 0)
      (goalActiveEmbed hp₀ α_star_A).ofLp = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k
    have hsig0 (ω : GoalWitnessSpace) :
        Real.sigmoid (X 0 ω ⬝ᵥ (goalActiveEmbed hp₀ α_star_A).ofLp) *
          (1 - Real.sigmoid (X 0 ω ⬝ᵥ (goalActiveEmbed hp₀ α_star_A).ofLp)) = 1 / 4 := by
      simp [α_star_A, goalActiveEmbed_def, Real.sigmoid_zero]; norm_num
    simp only [propensityFisherMatrix_apply, hsig0, Matrix.smul_apply, smul_eq_mul]
    fin_cases j <;> fin_cases k
    · simp only [Matrix.one_apply, ↓reduceIte, mul_one]
      rw [show (fun ω : GoalWitnessSpace ↦
          (1 / 4 : ℝ) * X 0 ω ⟨0, by decide⟩ * X 0 ω ⟨0, by decide⟩) =
          fun ω ↦ (1 / 4 : ℝ) * (X 0 ω 0) ^ 2 by ext ω; simp [Fin.zero_eta]; ring,
        integral_const_mul, hX0_sq 0, mul_one]
    · simp only [Matrix.one_apply]
      rw [ite_eq_right_iff.mpr (by decide), mul_zero]
      rw [show (fun ω : GoalWitnessSpace ↦
          (1 / 4 : ℝ) * X 0 ω ⟨0, by decide⟩ * X 0 ω ⟨1, by decide⟩) =
          fun ω ↦ (1 / 4 : ℝ) * (X 0 ω 0 * X 0 ω 1) by ext ω; simp [Fin.zero_eta, Fin.mk_one]; ring,
        integral_const_mul, hindep_X01.integral_fun_mul_eq_mul_integral
          (hX0_Lp 0 2 (by norm_num)).aestronglyMeasurable
          (hX0_Lp 1 2 (by norm_num)).aestronglyMeasurable,
        hX0_mean 0, zero_mul, mul_zero]
    · simp only [Matrix.one_apply]
      rw [ite_eq_right_iff.mpr (by decide), mul_zero]
      rw [show (fun ω : GoalWitnessSpace ↦
          (1 / 4 : ℝ) * X 0 ω ⟨1, by decide⟩ * X 0 ω ⟨0, by decide⟩) =
          fun ω ↦ (1 / 4 : ℝ) * (X 0 ω 1 * X 0 ω 0) by ext ω; simp [Fin.zero_eta, Fin.mk_one]; ring,
        integral_const_mul, hindep_X01.symm.integral_fun_mul_eq_mul_integral
          (hX0_Lp 1 2 (by norm_num)).aestronglyMeasurable
          (hX0_Lp 0 2 (by norm_num)).aestronglyMeasurable,
        hX0_mean 1, zero_mul, mul_zero]
    · simp only [Matrix.one_apply, ↓reduceIte, mul_one]
      rw [show (fun ω : GoalWitnessSpace ↦
          (1 / 4 : ℝ) * X 0 ω ⟨1, by decide⟩ * X 0 ω ⟨1, by decide⟩) =
          fun ω ↦ (1 / 4 : ℝ) * (X 0 ω 1) ^ 2 by ext ω; simp [Fin.mk_one]; ring,
        integral_const_mul, hX0_sq 1, mul_one]
  have hF_pos : (propensityFisherMatrix goalWitnessMeasure (X 0)
      (goalActiveEmbed hp₀ α_star_A).ofLp).PosDef := by
    rw [hF_eq]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hΓ_eq : designSecondMomentMatrix goalWitnessMeasure
      (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) =
      Matrix.of fun r c : Option (Fin 2) ↦ match r, c with
        | none, none => 1 / 2
        | some j, some k => if j = k then 1 else 0
        | _, _ => 0 := by
    have hind_A_Xj (j : Fin 2) :
        IndepFun (A 0) (fun ω : GoalWitnessSpace ↦ X 0 ω j) goalWitnessMeasure :=
      hindep_XA0.symm.comp measurable_id (measurable_pi_apply j)
    ext r c
    simp only [designSecondMomentMatrix_apply, Matrix.of_apply]
    cases r with
    | none =>
      cases c with
      | none => simpa [goalOutcomeDesignRow_def, sq] using hA0_sq
      | some k =>
        simp only [goalOutcomeDesignRow_def]
        rw [(hind_A_Xj k).integral_fun_mul_eq_mul_integral
          hA0_Lp.aestronglyMeasurable (hX0_Lp k 2 (by norm_num)).aestronglyMeasurable,
          hX0_mean k, mul_zero]
    | some j =>
      cases c with
      | none =>
        simp only [goalOutcomeDesignRow_def]
        rw [(hind_A_Xj j).symm.integral_fun_mul_eq_mul_integral
          (hX0_Lp j 2 (by norm_num)).aestronglyMeasurable hA0_Lp.aestronglyMeasurable,
          hX0_mean j, zero_mul]
      | some k =>
        simp only [goalOutcomeDesignRow_def]
        fin_cases j <;> fin_cases k <;> dsimp only
        · simpa [sq] using hX0_sq 0
        · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]
          rw [hindep_X01.integral_fun_mul_eq_mul_integral
            (hX0_Lp 0 2 (by norm_num)).aestronglyMeasurable
            (hX0_Lp 1 2 (by norm_num)).aestronglyMeasurable, hX0_mean 0, zero_mul]
        · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
          rw [hindep_X01.symm.integral_fun_mul_eq_mul_integral
            (hX0_Lp 1 2 (by norm_num)).aestronglyMeasurable
            (hX0_Lp 0 2 (by norm_num)).aestronglyMeasurable, hX0_mean 1, zero_mul]
        · simpa [sq] using hX0_sq 1
  have hΓ_pos : (designSecondMomentMatrix goalWitnessMeasure
      (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))).PosDef := by
    rw [hΓ_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext r c; cases r <;> cases c <;> simp [eq_comm]
    · have h01 : ((0 : Fin 2) = 1) = False := by decide
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_option, Fin.sum_univ_two,
        Matrix.of_apply, ite_true, h01, h10, ite_false]
      have hne_all : v none ≠ 0 ∨ v (some 0) ≠ 0 ∨ v (some 1) ≠ 0 := by
        by_contra! hall
        exact hv (funext fun o ↦ by
          cases o with | none => exact hall.1 | some j => fin_cases j <;> simp [hall])
      rcases hne_all with h0 | h1 | h2
      · have : 0 < (v none) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (v (some 0)), sq_nonneg (v (some 1))]
      · have : 0 < (v (some 0)) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (v none), sq_nonneg (v (some 1))]
      · have : 0 < (v (some 1)) ^ 2 := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (v none), sq_nonneg (v (some 0))]
  have hLp_out : ∀ k : Option (Fin 2),
      MemLp (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 goalWitnessMeasure := fun k ↦ by
    cases k with
    | none => exact hA0_Lp
    | some j => exact hX0_Lp j 2 (by norm_num)
  have hres_eq : ∀ ω, Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
      (fun o ↦ Option.casesOn o β_A_star β_star) = ε 0 ω := fun ω ↦ by
    simp [Y, dotProduct, Fintype.sum_option, Fin.sum_univ_two, goalOutcomeDesignRow_def, β_A_star,
      β_star]
  have hind_Z0_ε0 : IndepFun (fun ω : GoalWitnessSpace ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω))
      (ε 0) goalWitnessMeasure := by
    have hmap : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ goalOutcomeDesignRow p.2 p.1) := by
      refine Measurable.of_eval fun o ↦ ?_
      cases o with
      | none => exact measurable_snd
      | some j => exact (measurable_pi_apply j).comp measurable_fst
    exact hindep_XA_ε0.comp hmap measurable_id
  have hLpScore_out : ∀ k : Option (Fin 2),
      MemLp (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) 2 goalWitnessMeasure := by
    intro k
    have hcongr : (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) =
        fun ω ↦ ε 0 ω * goalOutcomeDesignRow (A 0 ω) (X 0 ω) k := by
      ext ω; rw [hres_eq ω]
    rw [hcongr]
    have hind_k : IndepFun (ε 0) (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k)
        goalWitnessMeasure :=
      hind_Z0_ε0.symm.comp measurable_id (measurable_pi_apply k)
    refine (memLp_two_iff_integrable_sq (hε0_Lp.aestronglyMeasurable.mul
      (hLp_out k).aestronglyMeasurable)).mpr ?_
    have hsq_eq : (fun x : GoalWitnessSpace ↦
        (ε 0 * fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) x ^ 2) =
        fun ω ↦ (ε 0 ω) ^ 2 * (goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) ^ 2 := by
      ext ω; simp [mul_pow]
    rw [hsq_eq]
    exact (hind_k.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
      hε0_Lp.integrable_sq (hLp_out k).integrable_sq
  have horth_out : ∀ k : Option (Fin 2),
      ∫ ω, (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k ∂goalWitnessMeasure = 0 := by
    intro k
    have hcongr : (fun ω ↦ (Y 0 ω - goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        fun o ↦ Option.casesOn o β_A_star β_star) *
        goalOutcomeDesignRow (A 0 ω) (X 0 ω) k) =
        fun ω ↦ ε 0 ω * goalOutcomeDesignRow (A 0 ω) (X 0 ω) k := by
      ext ω; rw [hres_eq ω]
    rw [hcongr]
    have hind_k : IndepFun (ε 0) (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) k)
        goalWitnessMeasure :=
      hind_Z0_ε0.symm.comp measurable_id (measurable_pi_apply k)
    rw [hind_k.integral_fun_mul_eq_mul_integral hε0_Lp.aestronglyMeasurable
      (hLp_out k).aestronglyMeasurable, hε0_mean, zero_mul]
  have hΩ_out_eq : olsScoreCovMatrix goalWitnessMeasure
      (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
      (fun o ↦ Option.casesOn o β_A_star β_star) =
      designSecondMomentMatrix goalWitnessMeasure
        (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) := by
    have heq := olsScoreCovMatrix_add_noise_eq_smul
      (fun o : Option (Fin 2) ↦ Option.casesOn o β_A_star β_star) hind_Z0_ε0 hLp_out hε0_Lp
    have hY_eq : Y 0 = fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω) ⬝ᵥ
        (fun o ↦ Option.casesOn o β_A_star β_star) + ε 0 ω := by
      ext ω; linarith [hres_eq ω]
    rw [hY_eq, heq, hε0_sq, one_smul]
  have hvar_out : ∀ j : Fin 2, 1 ≤ j.1 →
      0 < ((designSecondMomentMatrix goalWitnessMeasure
        (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹ *
        olsScoreCovMatrix goalWitnessMeasure
          (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)) (Y 0)
          (fun o ↦ Option.casesOn o β_A_star β_star) *
        (designSecondMomentMatrix goalWitnessMeasure
          (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹)
        (some j) (some j) := by
    intro j _
    rw [hΩ_out_eq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ_pos.det_pos.ne'),
      Matrix.one_mul]
    have hinv_pos : (designSecondMomentMatrix goalWitnessMeasure
        (fun ω ↦ goalOutcomeDesignRow (A 0 ω) (X 0 ω)))⁻¹.PosDef :=
      hΓ_pos.inv
    have hne_s : (Pi.single (some j) (1 : ℝ) : Option (Fin 2) → ℝ) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (some j))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hinv_pos.re_dotProduct_pos hne_s
  have hlam₁_rate : Tendsto (fun n : ℕ ↦ lam₁ n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp [lam₁]
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos,
        ← Real.rpow_neg hn_pos.le]
      congr 1; norm_num
    exact hpow.symm
  have hlam₁_div : Tendsto (fun n : ℕ ↦ lam₁ n * (n : ℝ) ^ (γ / 2 - 1)) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp [lam₁, γ]
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmin_each : ∀ n : ℕ, ∃ α_n : GoalWitnessSpace → EuclideanSpace ℝ (Fin 2),
      Measurable α_n ∧ ∀ ω, IsGoalMinimizer n (fun i ↦ A i ω) (streamDesignMatrix X n ω)
        (lam₁ n) (lam₂ n)
        (goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω) (streamDesignMatrix X n ω))
        (α_n ω) := by
    intro n
    let lam₂' : ℝ := if n = 0 then 1 else lam₂ n
    have hlam₂'_pos : 0 < lam₂' := by
      by_cases hn0 : n = 0
      · simp [lam₂', hn0]
      · simp only [lam₂', hn0, ↓reduceIte, lam₂]
        exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
    obtain ⟨α_n, hmeas_n, hmin_n⟩ := exists_measurable_unique_isGoalMinimizer n
      (a := fun ω i ↦ A i ω)
      (X := fun ω ↦ streamDesignMatrix X n ω)
      (w := fun ω ↦ goalAdaptiveWeights γ n (fun i ↦ Y i ω) (fun i ↦ A i ω)
        (streamDesignMatrix X n ω))
      (fun i ↦ measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i.1)))
      (fun i j ↦ by
        simp only [streamDesignMatrix_apply]
        exact (measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i.1))))
      (fun j ↦ by
        simp only [goalAdaptiveWeights_def, goalOlsCovariate_def]
        have hG : Measurable fun ω : GoalWitnessSpace ↦
            gramMatrix (goalOutcomeDesign n (fun i ↦ A i ω) (streamDesignMatrix X n ω)) := by
          refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
          simp only [gramMatrix_apply]
          refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
          have hent (o : Option (Fin 2)) : Measurable fun ω : GoalWitnessSpace ↦
              goalOutcomeDesign n (fun i ↦ A i ω) (streamDesignMatrix X n ω) i o := by
            simp only [goalOutcomeDesign_def, streamDesignMatrix_apply]
            cases o with
            | none => exact measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i.1))
            | some c' =>
              exact (measurable_pi_apply c').comp
                (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i.1)))
          exact (hent r).mul (hent c)
        have hGinv := (TauCeti.measurable_matrix_inv (m := Option (Fin 2))).comp hG
        have hXty (c : Option (Fin 2)) : Measurable fun ω : GoalWitnessSpace ↦
            ((goalOutcomeDesign n (fun i ↦ A i ω) (streamDesignMatrix X n ω))ᵀ *ᵥ
              fun i ↦ Y i ω) c := by
          simp only [Matrix.mulVec, dotProduct, goalOutcomeDesign_def,
            streamDesignMatrix_apply]
          refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
          have hY_m : Measurable fun ω : GoalWitnessSpace ↦ Y i.1 ω := by
            dsimp only [Y, X, ε]
            exact Measurable.add
              ((measurable_pi_apply (0 : Fin 2)).comp
                (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i.1))))
              (measurable_snd.comp (measurable_pi_apply i.1))
          cases c with
          | none =>
            exact Measurable.mul
              (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i.1))) hY_m
          | some c' =>
            exact Measurable.mul
              ((measurable_pi_apply c').comp
                (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i.1)))) hY_m
        have heq : (fun ω : GoalWitnessSpace ↦
            |multipleOlsEstimate (goalOutcomeDesign n (fun i ↦ A i ω)
              (streamDesignMatrix X n ω)) (fun i ↦ Y i ω) (some j)| ^ (-γ)) =
            fun ω ↦ |∑ c : Option (Fin 2),
              (gramMatrix (goalOutcomeDesign n (fun i ↦ A i ω)
                (streamDesignMatrix X n ω)))⁻¹ (some j) c *
              ((goalOutcomeDesign n (fun i ↦ A i ω) (streamDesignMatrix X n ω))ᵀ *ᵥ
                fun i ↦ Y i ω) c| ^ (-γ) := by
          ext ω; simp only [multipleOlsEstimate_def, Matrix.mulVec, dotProduct]
        rw [heq]
        exact (continuous_abs.measurable.pow_const (-γ)).comp
          (Finset.measurable_fun_sum Finset.univ fun c _ ↦
            Measurable.mul
              ((measurable_pi_apply c).comp ((measurable_pi_apply (some j)).comp hGinv))
              (hXty c)))
      (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 4 : ℝ)) hlam₂'_pos
      (fun ω j ↦ goalAdaptiveWeights_nonneg γ n _ _ _ j)
    refine ⟨α_n, hmeas_n, fun ω ↦ ?_⟩
    by_cases hn0 : n = 0
    · subst hn0; simp [isMinOn_iff, goalObjective_def, propensityNegLogLik_def, lam₁, lam₂]
    · have hlam₂_eq : lam₂' = lam₂ n := by simp [lam₂', hn0]
      rw [← hlam₂_eq]
      exact hmin_n ω
  choose α_hat hα_meas hα_min using hmin_each
  have hmain := theorem_oracle_property_goal hp₀ hindep_all hident_all hA0_bin hce hF_pos
    hΓ_pos hLp_out hLpScore_out horth_out
    (fun j ↦ hX0_Lp ⟨j.1, j.2.trans_le hp₀⟩ 3 (by norm_num))
    (fun j ↦ by fin_cases j; simp [β_star])
    (fun j hj ↦ by fin_cases j <;> simp at hj ⊢; simp [β_star])
    hvar_out (by norm_num : (1 : ℝ) < γ)
    (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    hlam₁_rate hlam₁_div hlam₁_rate
    (fun n ↦ (hα_meas n).aemeasurable)
    ⟨fun _ ↦ Set.univ, by simp, fun n ω _ ↦ hα_min n ω⟩
    (HasLaw.id (μ := multivariateGaussian 0
      (propensityFisherBlock11 hp₀ goalWitnessMeasure (X 0)
        (goalActiveEmbed hp₀ α_star_A).ofLp)⁻¹))
  exact ⟨GoalWitnessSpace, inferInstance, goalWitnessMeasure, inferInstance, X, A, Y, α_hat,
    hindep_all, hident_all, hA0_bin, hF_pos, hΓ_pos, fun n ↦ (hα_meas n).aemeasurable, hα_min,
    hmain.1, hmain.2⟩

end MeasurableSelectionAndWitness

end Papers.arxiv_2310_00250
