module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_06552.Consistency

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Score Central Limit Theorem for Multi-Stage LAGO Trials

This module formalizes the score drift vanishing and triangular-array central limit theorem for
normalized multi-stage Learn-As-you-GO (LAGO) estimating scores from Bing, Spiegelman, Nevo, and
Lok (`arXiv:2307.06552v1`):

1. **Adaptive-Intervention Score Drift Vanishing**: $O_P(1) \cdot o_P(1)$ decomposition showing
   that the adaptive-intervention perturbation in $\sqrt{n} \, \boldsymbol{U}_K^{(g)}(\beta^*)$
   converges in probability to zero (`tendsto_measureReal_scoreDrift_ge`).
2. **Score Central Limit Theorem**: error-replacement invariance and triangular-array
   Lindeberg–Feller weak convergence of the normalized estimating score at $\boldsymbol{\beta}^*$
   to `multivariateGaussian 0 (lagoMeatV ... βStar)`
   (`tendstoInDistribution_sqrt_smul_lagoEstEq_star`).

## Main declarations

* `Papers.arxiv_2307_06552.sigmaToTotalFin`: indexing equivalence between stage-center-patient
  triples and `Fin (totalSampleSize J N)`.
* `Papers.arxiv_2307_06552.tendsto_measureReal_scoreDrift_ge`: convergence in probability to
  zero of the adaptive-intervention score drift term.
* `Papers.arxiv_2307_06552.tendstoInDistribution_sqrt_smul_lagoEstEq_star`: weak convergence of
  the normalized LAGO score vector to `multivariateGaussian 0 V`.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Appendix `\ref{an_appendix_generallink}`, eqs. `(\ref{regular_glm_AN_general})`--
  `(\ref{U1+U22 general link})`: `tendsto_measureReal_scoreDrift_ge`,
  `tendstoInDistribution_sqrt_smul_lagoEstEq_star`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2307_06552

section ScoreCLT

/-- Indexing equivalence between `(k : Fin K, j : Fin (J k), i : Fin (N k j))` and
`Fin (totalSampleSize J N)`. -/
def sigmaToTotalFin {K : ℕ} (J : Fin K → ℕ) (N : (k : Fin K) → Fin (J k) → ℕ) :
    (Σ k : Fin K, Σ j : Fin (J k), Fin (N k j)) ≃ Fin (totalSampleSize J N) :=
  (Fintype.equivFinOfCardEq (by simp [totalSampleSize_def]))

/-- The adaptive-intervention drift term in `√n • U_K^{(g)}(β*)` converges in probability to `0`
via $O_P(1) \cdot o_P(1)$ decomposition. -/
theorem tendsto_measureReal_scoreDrift_ge
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : κ → (k : Fin K) → Fin (J k) → ℕ)
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hX_conv : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              ε n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω)
        inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K)
      (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω •
            (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
              glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar)‖}) l (𝓝 0) := by
  intro δ hδ
  have hIndep := fun n ↦ iIndepFun_all_errors J (N n) (X_rec n) (hX_meas n)
    (fun k x j ↦ hAdh k j (x j))
    (fun k ↦ measurable_pi_iff.mpr fun j ↦
      (hhAdh_cont k j).measurable.comp (measurable_pi_apply j))
    (ε n) (hε_meas n) ν_center (hCI n) (hCondLaw n)
  let C' : ℝ := max C_err 1
  have hC'_pos : 0 < C' := by positivity
  have hterm : ∀ k j η, 0 < η → Tendsto (fun n ↦ (P n).real
      {ω | η ≤ ‖((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ * ∑ i : Fin (N n k j), ε n k j i ω) •
        (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
          glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar)‖}) l (𝓝 0) := by
    intro k j η hη
    let W : ∀ n, Ω n → ℝ :=
      fun n ω ↦ (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ * ∑ i : Fin (N n k j), ε n k j i ω
    let Δ : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun n ω ↦
      glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
        glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar
    have hΔ_conv : ∀ r > 0, Tendsto (fun n ↦ (P n).real {ω | r ≤ ‖Δ n ω‖}) l (𝓝 0) := by
      have hCont : Continuous (fun a : EuclideanSpace ℝ (Fin p) ↦
          glmScoreFactor h a (z k j) βStar) :=
        (hh.continuous_deriv_one.comp
          ((continuous_designVec_left (z k j)).inner continuous_const)).smul
          (continuous_designVec_left (z k j))
      have hA_conv := tendsto_measureReal_actualIntervention_dist_ge
        (fun n ω ↦ X_rec n k ω j) (xLim k j) (hAdh k j) (hX_conv k j) (hhAdh_cont k j).continuousAt
      intro r hr
      simpa [Δ, dist_eq_norm] using
        tendsto_measureReal_dist_ge_of_continuousAt hA_conv hCont.continuousAt r hr
    have hW_cheb : ∀ (n : κ) {M : ℝ} (hM : 0 < M),
        (P n).real {ω | M ≤ |W n ω|} ≤ (C' / M) ^ 2 := by
      intro n M hM
      let c : ℝ := (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹
      let f : Fin (N n k j) → Ω n → ℝ := fun i ω ↦ c * ε n k j i ω
      have hf_meas : ∀ i, Measurable (f i) :=
        fun i ↦ measurable_const.mul (hε_meas n k j i)
      have hf_indep : iIndepFun f (P n) := by
        let idxMap : Fin (N n k j) → (Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j')) :=
          fun i ↦ ⟨k, j, i⟩
        have hidx : Function.Injective idxMap := fun i₁ i₂ h ↦ by
          have : (⟨k, j, i₁⟩ : Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j')) = ⟨k, j, i₂⟩ := h
          cases this; rfl
        exact ((hIndep n).1.precomp hidx).comp (fun _ x ↦ c * x)
          (fun _ ↦ measurable_const.mul measurable_id)
      have hf_bdd : ∀ i, MemLp (f i) 2 (P n) := fun i ↦
        MemLp.of_bound (hf_meas i).aestronglyMeasurable (|c| * C')
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left ((hε_bdd n k j i ω).trans (le_max_left _ _))
              (abs_nonneg _))
      have hf_mean : ∀ i, ∫ ω, f i ω ∂(P n) = 0 := fun i ↦ by
        rw [integral_const_mul]
        have hMap := (hIndep n).2 k j i
        have h0 : ∫ ω, ε n k j i ω ∂(P n) = 0 := by
          have h1 : (∫ e, e ∂((P n).map (ε n k j i))) = ∫ ω, ε n k j i ω ∂(P n) := by
            simpa using integral_map (hε_meas n k j i).aemeasurable aestronglyMeasurable_id
          rw [← h1, hMap]
          exact hν_mean k j
        rw [h0, mul_zero]
      have hSum_eq : W n = ∑ i : Fin (N n k j), f i := by
        ext ω
        rw [Finset.sum_apply]
        dsimp [W, f]
        rw [Finset.mul_sum]
      have hVar_le : ∫ ω, ‖W n ω‖ ^ 2 ∂(P n) ≤ C' ^ 2 := by
        have hind_sum := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (μ := P n)
          (s := Finset.univ) (fun i _ ↦ hf_bdd i) (fun i _ ↦ hf_mean i)
          (fun i _ j _ hij ↦ hf_indep.indepFun hij)
        have hW_norm : (fun ω ↦ ‖W n ω‖ ^ 2) = fun ω ↦ ‖∑ i : Fin (N n k j), f i ω‖ ^ 2 := by
          ext ω
          rw [hSum_eq, Finset.sum_apply]
        rw [hW_norm, hind_sum]
        have hterm_le : ∀ i : Fin (N n k j), ∫ ω, ‖f i ω‖ ^ 2 ∂(P n) ≤ c ^ 2 * C' ^ 2 := fun i ↦ by
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const (c ^ 2 * C' ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
          have h1 : ‖f i ω‖ ≤ |c| * C' := by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left ((hε_bdd n k j i ω).trans (le_max_left _ _))
              (abs_nonneg _)
          calc ‖f i ω‖ ^ 2
              ≤ (|c| * C') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = c ^ 2 * C' ^ 2 := by rw [mul_pow, sq_abs]
        calc ∑ i : Fin (N n k j), ∫ ω, ‖f i ω‖ ^ 2 ∂(P n)
            ≤ ∑ _ : Fin (N n k j), c ^ 2 * C' ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = ((N n k j : ℝ) * c ^ 2) * C' ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * C' ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg C')
            rcases Nat.eq_zero_or_pos (N n k j) with h0 | hpos
            · simp [h0]
            · have hle : N n k j ≤ totalSampleSize J (N n) := by
                rw [totalSampleSize_def]
                have hkj := Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (J k'), N n k' j')
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
                exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hkj
              have hTotPos : (0 : ℝ) < totalSampleSize J (N n) :=
                Nat.cast_pos.mpr (lt_of_lt_of_le hpos hle)
              have hcSq : c ^ 2 = (totalSampleSize J (N n) : ℝ)⁻¹ := by
                simp only [c, inv_pow, Real.sq_sqrt hTotPos.le]
              rw [hcSq, ← div_eq_mul_inv, div_le_one hTotPos]
              exact Nat.cast_le.mpr hle
          _ = C' ^ 2 := one_mul _
      have hInt : Integrable (fun ω ↦ ‖W n ω‖ ^ 2) (P n) := by
        have hMem :
            MemLp (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin (N n k j))), f i ω) 2 (P n) := by
          induction (Finset.univ : Finset (Fin (N n k j))) using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hf_bdd a).add ih
        have hEqW : (fun ω ↦ ‖W n ω‖ ^ 2) =
            fun ω ↦ ‖∑ i ∈ (Finset.univ : Finset (Fin (N n k j))), f i ω‖ ^ 2 := by
          ext ω
          rw [hSum_eq, Finset.sum_apply]
        rw [hEqW]
        exact (memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).1 hMem
      have hCheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hInt hM
      have hRealCheb : (P n).real {ω | M ≤ |W n ω|} ≤ (∫ ω, ‖W n ω‖ ^ 2 ∂(P n)) / M ^ 2 := by
        have hSetEq : {ω : Ω n | M ≤ |W n ω|} = {ω : Ω n | M ≤ ‖W n ω‖} := by
          ext ω; simp [Real.norm_eq_abs]
        rw [hSetEq, Measure.real_def]
        have hNonneg : 0 ≤ (∫ ω, ‖W n ω‖ ^ 2 ∂(P n)) / M ^ 2 :=
          div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg M)
        calc ((P n) {ω | M ≤ ‖W n ω‖}).toReal
            ≤ (ENNReal.ofReal ((∫ ω, ‖W n ω‖ ^ 2 ∂(P n)) / M ^ 2)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
          _ = (∫ ω, ‖W n ω‖ ^ 2 ∂(P n)) / M ^ 2 := ENNReal.toReal_ofReal hNonneg
      calc (P n).real {ω | M ≤ |W n ω|}
          ≤ (∫ ω, ‖W n ω‖ ^ 2 ∂(P n)) / M ^ 2 := hRealCheb
        _ ≤ C' ^ 2 / M ^ 2 := div_le_div_of_nonneg_right hVar_le (sq_nonneg M)
        _ = (C' / M) ^ 2 := (div_pow C' M 2).symm
    rw [Metric.tendsto_nhds]
    intro r hr
    let M : ℝ := C' * Real.sqrt (2 / r) + 1
    have hM_pos : 0 < M := by positivity
    have hChebBound : (C' / M) ^ 2 < r / 2 := by
      have hSqrtPos : 0 < Real.sqrt (2 / r) := Real.sqrt_pos.mpr (div_pos zero_lt_two hr)
      have hMgt : C' * Real.sqrt (2 / r) < M := by dsimp [M]; linarith
      have hDivLt : C' / M < (Real.sqrt (2 / r))⁻¹ := by
        rw [div_lt_iff₀ hM_pos, inv_mul_eq_div, lt_div_iff₀ hSqrtPos]
        exact hMgt
      calc (C' / M) ^ 2
          < ((Real.sqrt (2 / r))⁻¹) ^ 2 :=
            pow_lt_pow_left₀ hDivLt (div_nonneg hC'_pos.le hM_pos.le) two_ne_zero
        _ = (2 / r)⁻¹ := by rw [inv_pow, Real.sq_sqrt (div_nonneg (by norm_num) hr.le)]
        _ = r / 2 := by rw [inv_div]
    have hEvΔ : ∀ᶠ n in l, (P n).real {ω | η / M ≤ ‖Δ n ω‖} < r / 2 :=
      (Metric.tendsto_nhds.mp (hΔ_conv (η / M) (div_pos hη hM_pos)) (r / 2) (half_pos hr)).mono
        fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hn
    filter_upwards [hEvΔ] with n hnΔ
    have hSub : {ω : Ω n | η ≤ ‖W n ω • Δ n ω‖} ⊆
        {ω : Ω n | M ≤ |W n ω|} ∪ {ω : Ω n | η / M ≤ ‖Δ n ω‖} := by
      intro ω hω
      by_contra hNot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hNot
      have hProd : ‖W n ω • Δ n ω‖ < η := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |W n ω| * ‖Δ n ω‖
            ≤ M * ‖Δ n ω‖ := mul_le_mul_of_nonneg_right hNot.1.le (norm_nonneg _)
          _ < M * (η / M) := mul_lt_mul_of_pos_left hNot.2 hM_pos
          _ = η := mul_div_cancel₀ η hM_pos.ne'
      exact (not_le_of_gt hProd) hω
    have hProbLe : (P n).real {ω | η ≤ ‖W n ω • Δ n ω‖} ≤
        (C' / M) ^ 2 + (P n).real {ω | η / M ≤ ‖Δ n ω‖} :=
      (measureReal_mono hSub (measure_ne_top (P n) _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (hW_cheb n hM_pos) le_rfl))
    have hLe : (P n).real {ω | η ≤ ‖W n ω • Δ n ω‖} < r := by linarith
    simpa [W, Δ, Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hLe
  let M_cnt : ℕ := (Finset.univ : Finset (Σ k : Fin K, Fin (J k))).card
  have hFactor : ∀ n (ω : Ω n),
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω •
            (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
              glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar) =
      ∑ kj : (Σ k : Fin K, Fin (J k)),
        ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
            ∑ i : Fin (N n kj.1 kj.2), ε n kj.1 kj.2 i ω) •
          (glmScoreFactor h (hAdh kj.1 kj.2 (X_rec n kj.1 ω kj.2)) (z kj.1 kj.2) βStar -
            glmScoreFactor h (hAdh kj.1 kj.2 (xLim kj.1 kj.2)) (z kj.1 kj.2) βStar) := by
    intro n ω
    rw [← Fintype.sum_sigma', Finset.smul_sum]
    refine Finset.sum_congr rfl fun kj _ ↦ ?_
    rw [← Finset.sum_smul, smul_smul]
  rcases Nat.eq_zero_or_pos M_cnt with hM0 | hMpos
  · have hEmpty : IsEmpty (Σ k : Fin K, Fin (J k)) := Fintype.card_eq_zero_iff.mp hM0
    have hEmptySet : ∀ n,
        {ω : Ω n | δ ≤ ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω •
              (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar)‖} = ∅ := fun n ↦ by
      ext ω
      change δ ≤ ‖_‖ ↔ ω ∈ (∅ : Set (Ω n))
      rw [hFactor n ω, Fintype.sum_empty, norm_zero]
      exact ⟨fun h ↦ absurd h (not_le_of_gt hδ), fun h ↦ h.elim⟩
    simp_rw [hEmptySet, measureReal_empty]
    exact tendsto_const_nhds
  · have hNe : Nonempty (Σ k : Fin K, Fin (J k)) := Fintype.card_pos_iff.mp hMpos
    have hSumLim : Tendsto (fun n ↦ ∑ kj : (Σ k : Fin K, Fin (J k)), (P n).real
        {ω | δ / (M_cnt : ℝ) ≤
          ‖((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
              ∑ i : Fin (N n kj.1 kj.2), ε n kj.1 kj.2 i ω) •
            (glmScoreFactor h (hAdh kj.1 kj.2 (X_rec n kj.1 ω kj.2)) (z kj.1 kj.2) βStar -
              glmScoreFactor h
                (hAdh kj.1 kj.2 (xLim kj.1 kj.2)) (z kj.1 kj.2) βStar)‖}) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _ : (Σ k : Fin K, Fin (J k)), (0 : ℝ) := by rw [Finset.sum_const_zero]
      rw [h0]
      have hStepPos : 0 < δ / (M_cnt : ℝ) := div_pos hδ (Nat.cast_pos.mpr hMpos)
      exact tendsto_finsetSum Finset.univ fun (kj : Σ k : Fin K, Fin (J k)) _ ↦
        hterm kj.1 kj.2 (δ / (M_cnt : ℝ)) hStepPos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSumLim
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    have hSub :
        {ω : Ω n | δ ≤ ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω •
              (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar)‖} ⊆
        ⋃ kj ∈ (Finset.univ : Finset (Σ k : Fin K, Fin (J k))),
          {ω : Ω n | δ / (M_cnt : ℝ) ≤
            ‖((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
                ∑ i : Fin (N n kj.1 kj.2), ε n kj.1 kj.2 i ω) •
              (glmScoreFactor h (hAdh kj.1 kj.2 (X_rec n kj.1 ω kj.2)) (z kj.1 kj.2) βStar -
                glmScoreFactor h
                  (hAdh kj.1 kj.2 (xLim kj.1 kj.2)) (z kj.1 kj.2) βStar)‖} := by
      intro ω hω
      change δ ≤ ‖_‖ at hω
      rw [hFactor n ω] at hω
      by_contra hNot'
      have hNot : ∀ kj : (Σ k : Fin K, Fin (J k)),
          ‖((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
              ∑ i : Fin (N n kj.1 kj.2), ε n kj.1 kj.2 i ω) •
            (glmScoreFactor h (hAdh kj.1 kj.2 (X_rec n kj.1 ω kj.2)) (z kj.1 kj.2) βStar -
              glmScoreFactor h (hAdh kj.1 kj.2 (xLim kj.1 kj.2)) (z kj.1 kj.2) βStar)‖ <
          δ / (M_cnt : ℝ) := fun kj ↦
        lt_of_not_ge fun hkj ↦
          hNot' (Set.mem_iUnion.mpr ⟨kj, Set.mem_iUnion.mpr ⟨Finset.mem_univ kj, hkj⟩⟩)
      have hLe : ‖∑ kj : (Σ k : Fin K, Fin (J k)),
          ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
              ∑ i : Fin (N n kj.1 kj.2), ε n kj.1 kj.2 i ω) •
            (glmScoreFactor h (hAdh kj.1 kj.2 (X_rec n kj.1 ω kj.2)) (z kj.1 kj.2) βStar -
              glmScoreFactor h (hAdh kj.1 kj.2 (xLim kj.1 kj.2)) (z kj.1 kj.2) βStar)‖ < δ := by
        calc ‖∑ kj : (Σ k : Fin K, Fin (J k)), _‖
            ≤ ∑ kj : (Σ k : Fin K, Fin (J k)), ‖_‖ := norm_sum_le _ _
          _ < ∑ _ : (Σ k : Fin K, Fin (J k)), (δ / (M_cnt : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty (@Finset.univ_nonempty _ _ hNe) fun kj _ ↦ hNot kj
          _ = (M_cnt : ℝ) * (δ / (M_cnt : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
          _ = δ := mul_div_cancel₀ δ (Nat.cast_pos.mpr hMpos).ne'
      exact (not_le_of_gt hLe) hω
    exact (measureReal_mono hSub (measure_ne_top (P n) _)).trans (measureReal_biUnion_finset_le _ _)

/-- **Score Central Limit Theorem for LAGO estimating equations**: the normalized estimating
function evaluated at the true parameter `βStar` converges in distribution to
`multivariateGaussian 0 (lagoMeatV h J α σSq (fun k j ↦ hAdh k j (xLim k j)) z βStar)`. -/
theorem tendstoInDistribution_sqrt_smul_lagoEstEq_star
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N : ℕ → (k : Fin K) → Fin (J k) → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) atTop atTop)
    (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j)
    (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ))
      atTop (𝓝 (α k j)))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_meas : ∀ n k, Measurable (X_rec n k))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (hX_conv : ∀ k j δ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) atTop (𝓝 0))
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hε_meas : ∀ n k j i, Measurable (ε n k j i))
    (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν_center k j)]
    (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (hσSq : ∀ k j, ∫ e, e ^ 2 ∂(ν_center k j) = σSq k j)
    {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err)
    (hCI : ∀ n (k : Fin K), CondIndep
      ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
        (X_rec n k))
      (MeasurableSpace.comap
        (fun ω (m : Fin k) ↦
          ((fun j ↦ hAdh (finCastPred k m) j (X_rec n (finCastPred k m) ω j)),
            fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)) ↦
              ε n (finCastPred k m) r.1 r.2 ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω)
        inferInstance)
      (hX_meas n k).comap_le (P n))
    (hCondLaw : ∀ n (k : Fin K)
      (s : Set ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)),
      MeasurableSet s →
        (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
          (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) |
          (inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
            (X_rec n k)] =ᵐ[P n]
          fun _ ↦ (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦
            ν_center k r.1)).real s) :
    TendstoInDistribution
      (fun n ω ↦ (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar)
      atTop
      (id : EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q))
      P
      (multivariateGaussian 0 (lagoMeatV h J α σSq (fun k j ↦ hAdh k j (xLim k j)) z βStar)) := by
  let aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) :=
    fun k j ↦ hAdh k j (xLim k j)
  let V : Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
    lagoMeatV h J α σSq aLim z βStar
  have hσSq_nn : ∀ k j, 0 ≤ σSq k j := fun k j ↦ by
    rw [← hσSq k j]
    exact integral_nonneg fun e ↦ sq_nonneg e
  have hV_psd : V.PosSemidef :=
    posSemidef_lagoMeatV h J α σSq aLim z βStar
      (fun k j ↦ (hα_pos k j).le) hσSq_nn
  have hIndep := fun n ↦ iIndepFun_all_errors J (N n) (X_rec n) (hX_meas n)
    (fun k x j ↦ hAdh k j (x j))
    (fun k ↦ measurable_pi_iff.mpr fun j ↦
      (hhAdh_cont k j).measurable.comp (measurable_pi_apply j))
    (ε n) (hε_meas n) ν_center (hCI n) (hCondLaw n)
  let rowVec : ∀ n : ℕ, ℕ → Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun n m ω ↦
    if hm : m < totalSampleSize J (N n) then
      let idx := (sigmaToTotalFin J (N n)).symm ⟨m, hm⟩
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        (ε n idx.1 idx.2.1 idx.2.2 ω •
          glmScoreFactor h (aLim idx.1 idx.2.1) (z idx.1 idx.2.1) βStar)
    else 0
  have hrow_meas : ∀ n m, Measurable (rowVec n m) := fun n m ↦ by
    by_cases hm : m < totalSampleSize J (N n)
    · simp only [rowVec, hm, ↓reduceDIte]
      let idx := (sigmaToTotalFin J (N n)).symm ⟨m, hm⟩
      exact Measurable.const_smul
        (Measurable.smul_const (hε_meas n idx.1 idx.2.1 idx.2.2)
          (glmScoreFactor h (aLim idx.1 idx.2.1) (z idx.1 idx.2.1) βStar))
        ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹)
    · simp only [rowVec, hm, ↓reduceDIte]
      exact measurable_const
  let C_score : ℝ := Finset.univ.fold max 0
    (fun kj : Σ k : Fin K, Fin (J k) ↦ ‖glmScoreFactor h (aLim kj.1 kj.2) (z kj.1 kj.2) βStar‖)
  have hScore_le : ∀ k j, ‖glmScoreFactor h (aLim k j) (z k j) βStar‖ ≤ C_score := fun k j ↦
    (Finset.le_fold_max ‖glmScoreFactor h (aLim k j) (z k j) βStar‖).mpr
      (Or.inr ⟨⟨k, j⟩, Finset.mem_univ _, le_rfl⟩)
  let C_max : ℝ := max C_err 0 * C_score
  have hrow_bound : ∀ n m ω, m < totalSampleSize J (N n) →
      ‖rowVec n m ω‖ ≤ C_max / Real.sqrt (totalSampleSize J (N n) : ℝ) := fun n m ω hm ↦ by
    simp only [rowVec, hm, ↓reduceDIte]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.norm_eq_abs, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact mul_le_mul ((hε_bdd n _ _ _ ω).trans (le_max_left _ _))
      (hScore_le _ _) (norm_nonneg _) (by positivity)
  have hLp : ∀ n, ∀ m < totalSampleSize J (N n), MemLp (rowVec n m) 2 (P n) := fun n m hm ↦
    MemLp.of_bound (hrow_meas n m).aestronglyMeasurable
      (C_max / Real.sqrt (totalSampleSize J (N n) : ℝ))
      (ae_of_all _ fun ω ↦ hrow_bound n m ω hm)
  have hindep : ∀ n, iIndepFun
      ((Finset.range (totalSampleSize J (N n))).restrict (rowVec n)) (P n) := by
    intro n
    let gIdx : Fin (totalSampleSize J (N n)) → Σ k : Fin K, Σ j : Fin (J k), Fin (N n k j) :=
      fun m ↦ (sigmaToTotalFin J (N n)).symm m
    have hgIdx : Function.Injective gIdx := (sigmaToTotalFin J (N n)).symm.injective
    have hBase := (hIndep n).1.precomp hgIdx
    let ψ : ∀ _ : Fin (totalSampleSize J (N n)), ℝ → EuclideanSpace ℝ (ParamIdx p q) := fun m e ↦
      let idx := gIdx m
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        (e • glmScoreFactor h (aLim idx.1 idx.2.1) (z idx.1 idx.2.1) βStar)
    have hψ : ∀ m, Measurable (ψ m) := fun m ↦
      Measurable.const_smul
        (measurable_id.smul_const
          (glmScoreFactor h (aLim (gIdx m).1 (gIdx m).2.1) (z (gIdx m).1 (gIdx m).2.1) βStar))
        ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹)
    have hComp := hBase.comp ψ hψ
    let eFin : {x : ℕ // x ∈ Finset.range (totalSampleSize J (N n))} ≃
        Fin (totalSampleSize J (N n)) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_range.mp x.2⟩
        invFun := fun m ↦ ⟨m.1, Finset.mem_range.mpr m.isLt⟩
        left_inv := fun ⟨x, hx⟩ ↦ rfl
        right_inv := fun ⟨m, hm⟩ ↦ rfl }
    refine hComp.precomp eFin.injective |>.congr fun m ↦ ae_of_all (P n) fun ω ↦ ?_
    have hm : m.1 < totalSampleSize J (N n) := Finset.mem_range.mp m.2
    simp [rowVec, hm, ψ, gIdx, eFin]
  have hmean : ∀ n, ∀ m < totalSampleSize J (N n), ∫ ω, rowVec n m ω ∂(P n) = 0 := by
    intro n m hm
    simp only [rowVec, hm, ↓reduceDIte]
    rw [integral_smul, integral_smul_const]
    let idx := (sigmaToTotalFin J (N n)).symm ⟨m, hm⟩
    have hMap := (hIndep n).2 idx.1 idx.2.1 idx.2.2
    have h0 : ∫ ω, ε n idx.1 idx.2.1 idx.2.2 ω ∂(P n) = 0 := by
      have h1 : (∫ e, e ∂((P n).map (ε n idx.1 idx.2.1 idx.2.2))) =
          ∫ ω, ε n idx.1 idx.2.1 idx.2.2 ω ∂(P n) := by
        simpa using integral_map (hε_meas n idx.1 idx.2.1 idx.2.2).aemeasurable
          aestronglyMeasurable_id
      rw [← h1, hMap]
      exact hν_mean idx.1 idx.2.1
    change (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
      ((∫ ω, ε n idx.1 idx.2.1 idx.2.2 ω ∂(P n)) •
        glmScoreFactor h (aLim idx.1 idx.2.1) (z idx.1 idx.2.1) βStar) = 0
    rw [h0, zero_smul, smul_zero]
  have hlind : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ ∑ m ∈ Finset.range (totalSampleSize J (N n)),
        ∫ ω in {ω | δ < ‖rowVec n m ω‖}, ‖rowVec n m ω‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
    intro δ hδ
    have hSqrtTop : Tendsto (fun n ↦ Real.sqrt (totalSampleSize J (N n) : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun M ↦ by
        obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp htot (max M 0 ^ 2)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        exact (Real.le_sqrt_of_sq_le (hN₀ n hn)).trans' (le_max_left M 0)
    have hEvZero : ∀ᶠ n in atTop, C_max / Real.sqrt (totalSampleSize J (N n) : ℝ) ≤ δ := by
      rcases le_or_gt C_max 0 with hC0 | hCpos
      · exact Eventually.of_forall fun n ↦
          (div_nonpos_of_nonpos_of_nonneg hC0 (Real.sqrt_nonneg _)).trans hδ.le
      · obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hSqrtTop (C_max / δ)
        refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
        have hsqrtPos : 0 < Real.sqrt (totalSampleSize J (N n) : ℝ) :=
          lt_of_lt_of_le (by positivity) (hN₀ n hn)
        rw [div_le_iff₀ hsqrtPos]
        calc C_max = (C_max / δ) * δ := (div_mul_cancel₀ C_max hδ.ne').symm
          _ ≤ Real.sqrt (totalSampleSize J (N n) : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (hN₀ n hn) hδ.le
          _ = δ * Real.sqrt (totalSampleSize J (N n) : ℝ) := mul_comm _ _
    refine tendsto_nhds_of_eventually_eq (hEvZero.mono fun n hn ↦ ?_)
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm' : m < totalSampleSize J (N n) := Finset.mem_range.mp hm
    have hEmptySet : {ω : Ω n | δ < ‖rowVec n m ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hrow_bound n m ω hm').trans hn
    rw [hEmptySet, Measure.restrict_empty, integral_zero_measure]
  have hcov : ∀ a b : ParamIdx p q, Tendsto (fun n ↦ ∑ m ∈ Finset.range (totalSampleSize J (N n)),
      ∫ ω, rowVec n m ω a * rowVec n m ω b ∂(P n)) atTop (𝓝 (V a b)) := by
    intro a b
    have hSumEq : ∀ n : ℕ, (∑ m ∈ Finset.range (totalSampleSize J (N n)),
        ∫ ω, rowVec n m ω a * rowVec n m ω b ∂(P n)) =
        ∑ k : Fin K, ∑ j : Fin (J k), ((N n k j : ℝ) / (totalSampleSize J (N n) : ℝ)) *
          (σSq k j * (glmScoreFactor h (aLim k j) (z k j) βStar a *
            glmScoreFactor h (aLim k j) (z k j) βStar b)) := by
      intro n
      rcases Nat.eq_zero_or_pos (totalSampleSize J (N n)) with h0 | hPos
      · have hEach0 : ∀ k j, N n k j = 0 := fun k j ↦ by
          have hle : N n k j ≤ totalSampleSize J (N n) := by
            rw [totalSampleSize_def]
            have hkj := Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (J k'), N n k' j')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hkj
          omega
        simp [h0, hEach0]
      · have hTotPos : (0 : ℝ) < totalSampleSize J (N n) := Nat.cast_pos.mpr hPos
        have hRange : (∑ m ∈ Finset.range (totalSampleSize J (N n)),
            ∫ ω, rowVec n m ω a * rowVec n m ω b ∂(P n)) =
            ∑ m : Fin (totalSampleSize J (N n)),
              ∫ ω, rowVec n m.1 ω a * rowVec n m.1 ω b ∂(P n) :=
          Finset.sum_range fun m ↦ ∫ ω, rowVec n m ω a * rowVec n m ω b ∂(P n)
        rw [hRange, ← Equiv.sum_comp (sigmaToTotalFin J (N n))
          (fun m : Fin (totalSampleSize J (N n)) ↦
            ∫ ω, rowVec n m.1 ω a * rowVec n m.1 ω b ∂(P n))]
        simp_rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hEach : ∀ i : Fin (N n k j),
            ∫ ω, rowVec n ((sigmaToTotalFin J (N n)) ⟨k, j, i⟩).1 ω a *
              rowVec n ((sigmaToTotalFin J (N n)) ⟨k, j, i⟩).1 ω b ∂(P n) =
            (totalSampleSize J (N n) : ℝ)⁻¹ *
              (σSq k j * (glmScoreFactor h (aLim k j) (z k j) βStar a *
                glmScoreFactor h (aLim k j) (z k j) βStar b)) := by
          intro i
          have hm : ((sigmaToTotalFin J (N n)) ⟨k, j, i⟩).1 < totalSampleSize J (N n) :=
            ((sigmaToTotalFin J (N n)) ⟨k, j, i⟩).isLt
          simp only [rowVec, hm, ↓reduceDIte, Fin.eta]
          rw [Equiv.symm_apply_apply]
          have hpt : (fun ω : Ω n ↦
              ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
                (ε n k j i ω • glmScoreFactor h (aLim k j) (z k j) βStar)) a *
              ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
                (ε n k j i ω • glmScoreFactor h (aLim k j) (z k j) βStar)) b) =
              fun ω : Ω n ↦
                ((totalSampleSize J (N n) : ℝ)⁻¹ *
                  (glmScoreFactor h (aLim k j) (z k j) βStar a *
                    glmScoreFactor h (aLim k j) (z k j) βStar b)) * (ε n k j i ω ^ 2) := by
            ext ω
            simp only [PiLp.smul_apply, smul_eq_mul]
            have hsq : (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
                (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ =
                (totalSampleSize J (N n) : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hTotPos.le]
            calc ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
                    (ε n k j i ω * glmScoreFactor h (aLim k j) (z k j) βStar a)) *
                  ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
                    (ε n k j i ω * glmScoreFactor h (aLim k j) (z k j) βStar b))
                = ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ *
                    (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹) *
                    (glmScoreFactor h (aLim k j) (z k j) βStar a *
                      glmScoreFactor h (aLim k j) (z k j) βStar b) * (ε n k j i ω ^ 2) := by
                  ring
              _ = ((totalSampleSize J (N n) : ℝ)⁻¹ *
                    (glmScoreFactor h (aLim k j) (z k j) βStar a *
                      glmScoreFactor h (aLim k j) (z k j) βStar b)) * (ε n k j i ω ^ 2) := by
                  rw [hsq]
          rw [hpt, integral_const_mul]
          have hMap := (hIndep n).2 k j i
          have hEsq : ∫ ω, ε n k j i ω ^ 2 ∂(P n) = σSq k j := by
            have h1 : (∫ e : ℝ, e ^ 2 ∂((P n).map (ε n k j i))) = ∫ ω, ε n k j i ω ^ 2 ∂(P n) := by
              simpa using integral_map (hε_meas n k j i).aemeasurable
                (continuous_pow 2).aestronglyMeasurable
            rw [← h1, hMap]
            exact hσSq k j
          rw [hEsq]
          ring
        simp_rw [hEach]
        simp [div_eq_mul_inv]
        ring
    simp_rw [hSumEq]
    have hV_eq : V a b = ∑ k : Fin K, ∑ j : Fin (J k), α k j *
        (σSq k j * (glmScoreFactor h (aLim k j) (z k j) βStar a *
          glmScoreFactor h (aLim k j) (z k j) βStar b)) := by
      simp [V, lagoMeatV_def, Matrix.sum_apply, outerProd_apply, mul_assoc]
    rw [hV_eq]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      (hRatio k j).mul_const _
  have hMain : TendstoInDistribution
      (fun n ω ↦ ∑ m ∈ Finset.range (totalSampleSize J (N n)), rowVec n m ω)
      atTop id P (multivariateGaussian 0 V) :=
    tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hV_psd hLp hindep hmean hlind
      hcov HasLaw.id
  have hMainEq : ∀ n ω, (∑ m ∈ Finset.range (totalSampleSize J (N n)), rowVec n m ω) =
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar := fun n ω ↦ by
    rw [Finset.sum_range fun m ↦ rowVec n m ω,
      ← Equiv.sum_comp (sigmaToTotalFin J (N n))
        (fun m : Fin (totalSampleSize J (N n)) ↦ rowVec n m.1 ω)]
    simp_rw [Fintype.sum_sigma, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : ((sigmaToTotalFin J (N n)) ⟨k, j, i⟩).1 < totalSampleSize J (N n) :=
      ((sigmaToTotalFin J (N n)) ⟨k, j, i⟩).isLt
    simp only [rowVec, hm, ↓reduceDIte, Fin.eta]
    rw [Equiv.symm_apply_apply]
  simp_rw [hMainEq] at hMain
  have hFullMeas : ∀ n, AEMeasurable (fun ω ↦
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar) (P n) := by
    intro n
    let S : Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun ω ↦
      ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
        ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar
    have hS : Measurable S := by
      refine Finset.measurable_fun_sum Finset.univ fun k _ ↦
        Finset.measurable_fun_sum Finset.univ fun j _ ↦
          Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hXkj : Measurable (fun ω ↦ X_rec n k ω j) :=
        (measurable_pi_apply j).comp (hX_meas n k)
      have hAkj : Measurable (fun ω ↦ hAdh k j (X_rec n k ω j)) :=
        (hhAdh_cont k j).measurable.comp hXkj
      have hFcont : Continuous (fun a : EuclideanSpace ℝ (Fin p) ↦
          glmScoreFactor h a (z k j) βStar) :=
        (hh.continuous_deriv_one.comp
          ((continuous_designVec_left (z k j)).inner continuous_const)).smul
          (continuous_designVec_left (z k j))
      exact (hε_meas n k j i).smul (hFcont.measurable.comp hAkj)
    exact (hS.const_smul ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hMain hFullMeas fun δ hδ ↦ ?_
  have hDiff : ∀ n (ω : Ω n),
      dist ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar)
        ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω • glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar) =
      ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω •
            (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
              glmScoreFactor h (hAdh k j (xLim k j)) (z k j) βStar)‖ := fun n ω ↦ by
    rw [dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  simp_rw [hDiff]
  exact tendsto_measureReal_scoreDrift_ge hh βStar N z X_rec hX_meas hAdh hhAdh_cont xLim hX_conv
    ε hε_meas ν_center hν_mean hε_bdd hCI hCondLaw δ hδ

end ScoreCLT

end Papers.arxiv_2307_06552
