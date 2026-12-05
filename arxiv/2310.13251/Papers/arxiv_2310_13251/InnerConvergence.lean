module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2310_13251.Defs
public import Papers.arxiv_2310_13251.SarahVariance

import Papers.arxiv_2310_13251.InnerDescent
import Papers.arxiv_2310_13251.SearchDirection

/-!
# Inner-Loop Sublinear Convergence (`Theorem 1` and `Corollary 1`)

Inner-loop epoch Lyapunov inequalities and sublinear convergence rates for the stochastic proximal
conjugate gradient methods (both the non-restarted method and the deterministic-restart method)
under `L`-average smoothness, bounded Fletcher–Reeves ratios, and strong Wolfe curvature,
formalizing Section 4.3 and Appendix C
of Wang and Peng, *Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth Optimization*
(`arXiv:2310.13251`, `SCG.tex`).

## Main declarations

* `Papers.arxiv_2310_13251.integral_compositeObj_epoch_le_alg1`,
  `Papers.arxiv_2310_13251.integral_compositeObj_epoch_le_alg2`: intermediate epoch Lyapunov
  descent inequalities combining inner-loop descent, SARAH variance recursion, search-direction
  bounds, and `Thm1ParamCond`.
* `Papers.arxiv_2310_13251.theorem1_alg1`,
  `Papers.arxiv_2310_13251.theorem1_alg1_gradMapping_upper`,
  `Papers.arxiv_2310_13251.theorem1_alg1_uniform`,
  `Papers.arxiv_2310_13251.theorem1_alg1_gradMapping_upper_uniform`,
  `Papers.arxiv_2310_13251.theorem1_alg2`,
  `Papers.arxiv_2310_13251.theorem1_alg2_gradMapping_upper`,
  `Papers.arxiv_2310_13251.theorem1_alg2_uniform`,
  `Papers.arxiv_2310_13251.theorem1_alg2_gradMapping_upper_uniform`: inner-loop sublinear
  convergence bounds for the non-restarted and restarted algorithms (using
  `ProbabilityTheory.uniformFinMeasure` for uniform inner-iterate expectation).
* `Papers.arxiv_2310_13251.corollary1_alg1`,
  `Papers.arxiv_2310_13251.corollary1_alg1_uniform`,
  `Papers.arxiv_2310_13251.corollary1_alg2`,
  `Papers.arxiv_2310_13251.corollary1_alg2_uniform`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg1_of_le`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg1_of_epoch_ge`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg2_of_le`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg2_of_epoch_ge`: sharpened `c₂ ≤ 1 / 3` (`c₂ < 1 / 5`)
  convergence rates with `scgXi2`, `scgC2`, and single-epoch `IsEpsOptimal` guarantees.

## Source correspondence

Read against `SCG.tex` (Section 4.3 and Appendix C):
* Appendix C, lines 1419–1426:
  `Papers.arxiv_2310_13251.integral_compositeObj_epoch_le_alg1`,
  `Papers.arxiv_2310_13251.integral_compositeObj_epoch_le_alg2`.
* Section 4.3, Theorem 1 (`\label{theorem1}`, lines 521–543) and Appendix C
  (lines 1351–1443, including `\widetilde{w}_s \sim U(\{w_k^{(s)}\})` at line 1427 via
  `ProbabilityTheory.uniformFinMeasure`): `Papers.arxiv_2310_13251.theorem1_alg1`,
  `Papers.arxiv_2310_13251.theorem1_alg1_gradMapping_upper`,
  `Papers.arxiv_2310_13251.theorem1_alg1_uniform`,
  `Papers.arxiv_2310_13251.theorem1_alg2`,
  `Papers.arxiv_2310_13251.theorem1_alg2_gradMapping_upper`,
  `Papers.arxiv_2310_13251.theorem1_alg2_uniform`.
* Section 4.3, lines 552–589:
  `Papers.arxiv_2310_13251.corollary1_alg1`, `Papers.arxiv_2310_13251.corollary1_alg2`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg1_of_le`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg1_of_epoch_ge`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg2_of_le`,
  `Papers.arxiv_2310_13251.isEpsOptimal_alg2_of_epoch_ge`.

## Source notes

In `theorem1_alg1` and `corollary1_alg1`, the non-restarted initial epoch direction satisfies the
repaired `SearchDirection` alignment and variance hypotheses (`-⟪v 0, d 0⟫ ≤ (1 / (1 - c₂)) ‖v 0‖²`
and `∫ |‖d 0‖² - ‖v 0‖²| ≤ τ σ²`), while `theorem1_alg2` and `corollary1_alg2` use the
intended descent restart `d 0 = -v 0 = -∇f(w 0)` from Algorithm 2 (line 362) and Appendix A (line
1238) rather than the missing minus sign in lines 538 and 584.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Private epoch assembly helpers -/

section PrivateHelpers

private lemma memLp_iterate_of_momentum {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ} {w y : ℕ → Ω → H} {m : ℕ}
    (hw0 : MemLp (w 0) 2 μ) (hy : ∀ j ≤ m, MemLp (y j) 2 μ)
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω)) :
    ∀ j ≤ m + 1, MemLp (w j) 2 μ := by
  intro j
  induction j with
  | zero => intro _; exact hw0
  | succ j ih =>
    intro hj
    have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have hweq : w (j + 1) = (1 - γ) • w j + γ • y j := by
      ext ω; simp [hw j hj_mem ω, scgMomentumStep_def]
    rw [hweq]
    exact ((ih (by omega)).const_smul (1 - γ)).add ((hy j (by omega)).const_smul γ)

private lemma integrable_norm_y_sub_w_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ} {w y : ℕ → Ω → H} {m : ℕ}
    (hw0 : MemLp (w 0) 2 μ) (hy : ∀ j ≤ m, MemLp (y j) 2 μ)
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω)) :
    ∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖y k ω - w k ω‖ ^ 2) μ := by
  have hwL2 := memLp_iterate_of_momentum hw0 hy hw
  intro k hk
  have hk_le : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact ((hy k hk_le).sub (hwL2 k (hk_le.trans (Nat.le_succ m)))).integrable_norm_pow
    (by norm_num)

private lemma memLp_miniBatchAvg' {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {u : Fin n → Ω → H}
    (hu : ∀ i, MemLp (u i) 2 μ) (S : Finset (Fin n)) :
    MemLp (fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ u i ω) S) 2 μ := by
  rw [show (fun ω ↦ ProbabilityTheory.miniBatchAvg (fun i ↦ u i ω) S) =
      (#S : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ S, u i ω by
    ext ω; simp only [ProbabilityTheory.miniBatchAvg_def, Pi.smul_apply]]
  exact (memLp_finsetSum S fun i _ ↦ hu i).const_smul (#S : ℝ)⁻¹

private lemma memLp_finiteSumGrad' {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {g : Fin n → H → H} {w : Ω → H}
    (hg : ∀ i, MemLp (fun ω ↦ g i (w ω)) 2 μ) :
    MemLp (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) 2 μ := by
  rw [show (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) =
      (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, g i (w ω) by
    ext ω; simp only [TauCeti.finiteSumGrad_def, Pi.smul_apply]]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hg i).const_smul (n : ℝ)⁻¹

private lemma memLp_sarahGradUpdate_sub' {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n b : ℕ} {g : Fin n → H → H}
    {B : Ω → Finset (Fin n)} {wPrev wCurr vPrev : Ω → H}
    (hB_meas : Measurable[m₀] B)
    (hB_mem : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (hg_L2 : ∀ i, MemLp (fun ω ↦ g i (wCurr ω) - g i (wPrev ω)) 2 μ) :
    MemLp (fun ω ↦ sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω) 2 μ := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
  have heq : (fun ω ↦ sarahGradUpdate g (B ω) (wPrev ω) (wCurr ω) (vPrev ω) - vPrev ω) =
      fun ω ↦ ∑ S ∈ P, Set.indicator {ω' | B ω' = S} (fun ω' ↦
        ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω') - g i (wPrev ω')) S) ω := by
    ext ω; rw [sarahGradUpdate_sub_self]
    classical
    have hterm : ∀ S ∈ P, Set.indicator {ω' | B ω' = S} (fun ω' ↦
        ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω') - g i (wPrev ω')) S) ω =
        if S = B ω then
          ProbabilityTheory.miniBatchAvg (fun i ↦ g i (wCurr ω) - g i (wPrev ω)) (B ω)
        else 0 := fun S _ ↦ by
      by_cases h : S = B ω
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.2 fun h ↦ absurd (hB_mem ω) h]
  rw [heq]
  exact memLp_finsetSum P fun S _ ↦
    (memLp_miniBatchAvg' hg_L2 S).indicator (hB_meas (measurableSet_singleton S)).nullMeasurableSet

private lemma integrable_norm_grad_sub_sarah_sq {Ω H : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℕ m₀} {n b m : ℕ} {L γ : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {w y v : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hSmooth : HasAvgSmoothGrad L f g) (hw0 : MemLp (w 0) 2 μ) (hy : ∀ j ≤ m, MemLp (y j) 2 μ)
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω)) :
    ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2) μ := by
  have hwL2 := memLp_iterate_of_momentum hw0 hy hw
  have hgL2 : ∀ j ≤ m, ∀ i, MemLp (fun ω ↦ g i (w j ω)) 2 μ := fun j hj i ↦
    hSmooth.memLp_grad_comp i (hwL2 j (hj.trans (Nat.le_succ m)))
  have hvL2 : ∀ j ≤ m, MemLp (v j) 2 μ := by
    intro j
    induction j with
    | zero =>
      intro _; rw [show v 0 = fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω) from funext hv0]
      exact memLp_finiteSumGrad' (hgL2 0 (Nat.zero_le m))
    | succ j ih =>
      intro hj; have hj_lt : j < m := Nat.lt_of_succ_le hj
      rw [show v (j + 1) = (fun ω ↦ sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω) -
          v j ω) + v j by ext ω; simp [hv_step j hj_lt ω]]
      exact (memLp_sarahGradUpdate_sub' (hB j hj_lt).measurable (hB j hj_lt).mem_powersetCard
        fun i ↦ (hgL2 (j + 1) hj i).sub (hgL2 j hj_lt.le i)).add (ih hj_lt.le)
  intro k hk
  have hk_le : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact ((memLp_finiteSumGrad' (hgL2 k hk_le)).sub (hvL2 k hk_le)).integrable_norm_pow
    (by norm_num)

private lemma sum_sq_geom_le {βHat : ℝ} (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, βHat ^ (2 * k) ≤ 1 / (1 - βHat ^ 2) := by
  have hsq : βHat ^ 2 < 1 := by nlinarith
  have hrew : ∑ k ∈ Finset.range m, βHat ^ (2 * k) = ∑ k ∈ Finset.range m, (βHat ^ 2) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ pow_mul βHat 2 k
  rw [hrew, geom_sum_eq hsq.ne m]
  have hneg : ((βHat ^ 2) ^ m - 1) / (βHat ^ 2 - 1) = (1 - (βHat ^ 2) ^ m) / (1 - βHat ^ 2) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hneg]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (sq_nonneg _) m)) (sub_pos.2 hsq).le

private lemma sum_Icc_shift_eq_range {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] (d : ℕ → Ω → H) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ := by
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, hk⟩, by simp⟩

private lemma abs_beta_le_of_bounded {Ω H : Type*} [NormedAddCommGroup H] {m : ℕ} {βHat : ℝ}
    {v : ℕ → Ω → H} {β : ℕ → Ω → ℝ} (hβ0 : 0 ≤ βHat)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ betaFR (v (k - 1) ω) (v k ω))
    (hv : ∀ k ∈ Finset.Icc 1 m, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - 1) ω‖ ^ 2) :
    ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ βHat :=
  fun k hk ω ↦ abs_le_of_abs_le_betaFR hβ0 (hβ k hk ω) (hv k hk ω)

private lemma searchDir_sum_le_of_dirBound_sum {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ} {c₂ α βHat τ σ cDir : ℝ}
    {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α)
    (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (hcDir : 0 ≤ cDir)
    (hsum_dir : ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k ≤ cDir)
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ betaFR (v (k - 1) ω) (v k ω))
    (hv : ∀ k ∈ Finset.Icc 1 m, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - 1) ω‖ ^ 2)
    (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ) :
    ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ ≤
      cDir * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + (1 / (1 - βHat ^ 2)) * τ * σ ^ 2 := by
  rw [sum_Icc_shift_eq_range]
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans hdev
  have hv0_nonneg : 0 ≤ ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : 0 ≤ cDir * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := mul_nonneg hcDir hv0_nonneg
    have h2 : 0 ≤ (1 / (1 - βHat ^ 2)) * τ * σ ^ 2 := by
      rw [mul_assoc]; exact mul_nonneg (div_nonneg zero_le_one (by nlinarith)) hτσ
    simp only [Finset.range_zero, Finset.sum_empty]; linarith
  · have hIntD0 : Integrable (fun ω ↦ ‖d 0 ω‖ ^ 2) μ :=
      hIntD 1 (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
    have hdiff_int : Integrable (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) μ :=
      (hIntD0.sub hv0_int).abs
    let v' : ℕ → Ω → H := fun k ω ↦ if k < m then v k ω else 0
    let d' : ℕ → Ω → H := fun k ω ↦ if k < m then d k ω else 0
    let β' : ℕ → Ω → ℝ := fun k ω ↦ if k < m then β k ω else 0
    have hsum_eq : ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ =
        ∑ k ∈ Finset.range m, ∫ ω, ‖d' k ω‖ ^ 2 ∂μ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      simp only [d', hkm, ↓reduceIte]
    rw [hsum_eq]
    have hv0' : v' 0 = v 0 := funext fun ω ↦ by simp [v', hm]
    have hd0' : d' 0 = d 0 := funext fun ω ↦ by simp [d', hm]
    have hd' : ∀ k ω, d' (k + 1) ω = -v' (k + 1) ω + β' (k + 1) ω • d' k ω := by
      intro k ω; by_cases hk : k + 1 < m
      · have hkm : k < m := by omega
        simpa [d', v', β', hk, hkm] using hd (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ω
      · simp [d', v', β', hk]
    have hβ' : ∀ k ω, |β' (k + 1) ω| ≤ betaFR (v' k ω) (v' (k + 1) ω) := by
      intro k ω; by_cases hk : k + 1 < m
      · have hkm : k < m := by omega
        simpa [β', v', hk, hkm] using hβ (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ω
      · simp [β', hk, betaFR_nonneg]
    have hv' : ∀ k ω, ‖v' (k + 1) ω‖ ^ 2 ≤ βHat * ‖v' k ω‖ ^ 2 := by
      intro k ω; by_cases hk : k + 1 < m
      · have hkm : k < m := by omega
        simpa [v', hk, hkm] using hv (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ω
      · simp [v', hk, mul_nonneg hβ0 (sq_nonneg _)]
    have hwolfe' : ∀ k ω, |⟪v' (k + 1) ω, d' k ω⟫_ℝ| ≤ -c₂ * ⟪v' k ω, d' k ω⟫_ℝ := by
      intro k ω; by_cases hk : k + 1 < m
      · have hkm : k < m := by omega
        simpa [v', d', hk, hkm] using hwolfe k hkm ω
      · by_cases hkm : k < m
        · have h0 := (abs_nonneg (⟪v (k + 1) ω, d k ω⟫_ℝ)).trans (hwolfe k hkm ω)
          simpa [v', d', hk, hkm] using h0
        · simp [v', d', hk, hkm]
    have hpt : ∀ k : ℕ, ∫ ω, ‖d' k ω‖ ^ 2 ∂μ ≤
        dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * k) * τ * σ ^ 2 := fun k ↦ by
      simpa [hv0'] using integral_norm_searchDir_sq_le_alg1 hc₂0 hc₂1 hα hβ0 hβ1
        (by simpa [hv0'] using hv0_int) (by simpa [hv0', hd0'] using hdiff_int)
        (fun ω ↦ by simpa [hv0', hd0'] using hinit ω) (by simpa [hv0', hd0'] using hdev)
        hd' hβ' hv' hwolfe' k
    calc ∑ k ∈ Finset.range m, ∫ ω, ‖d' k ω‖ ^ 2 ∂μ
        ≤ ∑ k ∈ Finset.range m,
            (dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * k) * τ * σ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (∑ k ∈ Finset.range m, dirBoundCoeff α βHat k) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
            (∑ k ∈ Finset.range m, βHat ^ (2 * k)) * (τ * σ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ ≤ cDir * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + (1 / (1 - βHat ^ 2)) * (τ * σ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hsum_dir hv0_nonneg)
            (mul_le_mul_of_nonneg_right (sum_sq_geom_le hβ0 hβ1 m) hτσ)
      _ = cDir * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + (1 / (1 - βHat ^ 2)) * τ * σ ^ 2 := by ring

private lemma integrable_norm_finiteSumGrad_sq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H} {w : Ω → H} (hSmooth : HasAvgSmoothGrad L f g)
    (hw : MemLp w 2 μ) : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w ω)‖ ^ 2) μ :=
  (memLp_finiteSumGrad' fun i ↦ hSmooth.memLp_grad_comp i hw).integrable_norm_pow (by norm_num)

private lemma epoch_lyapunov_of_inner_and_dir_coeff {Ω H : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n b m : ℕ} {L γ η₁ η₂ c₂ α βHat τ σ cDir : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H} {φ : H → EReal} {ℱ : Filtration ℕ m₀}
    {w y d v : ℕ → Ω → H} {β : ℕ → Ω → ℝ} {B : ℕ → Ω → Finset (Fin n)} {G : ℕ → Ω → ℝ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α)
    (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (hγ0 : 0 ≤ γ) (hcDir : 0 ≤ cDir)
    (hsum_dir : ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k ≤ cDir)
    (hParam : Thm1ParamCond n b m L γ η₂)
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
    (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ betaFR (v (k - 1) ω) (v k ω))
    (hv : ∀ k ∈ Finset.Icc 1 m, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - 1) ω‖ ^ 2)
    (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j))
    (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j ≤ m, MemLp (y j) 2 μ)
    (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)
    (hInner : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ∑ k ∈ Finset.Icc 1 m, ∫ ω, ‖d (k - 1) ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * (cDir * βHat ^ 2) *
          ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by
  have hSarah := sum_integral_norm_grad_sub_sarah_sq_le_mul hb1 hbn hn2 hSmooth hw_meas hv_meas
    hw0_L2 (fun j hj ↦ hy_L2 j hj.le) hB hv0 hv_step
    (fun j hj ω ↦ hw j (Finset.mem_range.2 (by omega)) ω)
  have hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ := by
    have h := integrable_norm_finiteSumGrad_sq hSmooth hw0_L2
    simpa only [hv0] using h
  have hDir := searchDir_sum_le_of_dirBound_sum hc₂0 hc₂1 hα hβ0 hβ1 hcDir hsum_dir hv0_int
    hinit hdev hd hβ hv hwolfe hIntD
  simp_rw [hv0] at hDir
  have hcV : 0 ≤ γ * (1 + 2 * η₂ ^ 2) := mul_nonneg hγ0 (by positivity)
  have hcD : 0 ≤ γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 := mul_nonneg hcV (sq_nonneg βHat)
  have hS_mul := mul_le_mul_of_nonneg_left hSarah hcV
  have hD_mul := mul_le_mul_of_nonneg_left hDir hcD
  have hY_nonneg : 0 ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [thm1ParamCond_def] at hParam
  let sY : ℝ := ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ
  let pC : ℝ := (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) *
    L ^ 2 * γ ^ 2 * (m : ℝ) - (2 / η₂ - L * γ - 3)
  have hP_mul :=
    mul_le_mul_of_nonneg_left hParam (mul_nonneg (div_nonneg hγ0 zero_le_two) hY_nonneg)
  have hY_comb : γ * (1 + 2 * η₂ ^ 2) *
        ((((n - b : ℝ) * L ^ 2 * γ ^ 2 * (m : ℝ)) / ((b : ℝ) * (n - 1 : ℝ))) * sY) -
      (γ / 2) * (2 / η₂ - L * γ - 3) * sY ≤ 0 := by
    calc γ * (1 + 2 * η₂ ^ 2) *
          ((((n - b : ℝ) * L ^ 2 * γ ^ 2 * (m : ℝ)) / ((b : ℝ) * (n - 1 : ℝ))) * sY) -
          (γ / 2) * (2 / η₂ - L * γ - 3) * sY
        = (γ / 2 * sY) * pC := by dsimp only [sY, pC]; ring
      _ ≤ (γ / 2 * sY) * 0 := hP_mul
      _ = 0 := mul_zero _
  have halg_d : γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 *
        (cDir * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
          (1 / (1 - βHat ^ 2)) * τ * σ ^ 2) +
      (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 =
      γ * (1 + 2 * η₂ ^ 2) * (cDir * βHat ^ 2) *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by ring
  linarith

private lemma sum_dirBoundCoeff_le_full {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k ≤ α / ((1 - βHat) ^ 2 * (1 + βHat)) := by
  have h1 : 1 ≤ phiAux c₂ := by rw [phiAux_def, one_le_div (sub_pos.2 hc₂1)]; linarith
  refine (sum_dirBoundCoeff_le_mul_one_sub_pow hβ0 hβ1 (h1.trans hα) m).trans ?_
  refine div_le_div_of_nonneg_right ?_ (mul_pos (sq_pos_of_pos (sub_pos.2 hβ1)) (by linarith)).le
  simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hβ0 m)) (by linarith : 0 ≤ α)

private lemma avg_gradMapping_le_of_epoch {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n m : ℕ} {γ η₁ c₁ c₂ : ℝ} {f : Fin n → H → ℝ} {φ : H → EReal}
    {w y d : ℕ → Ω → H} {η : ℕ → Ω → ℝ≥0} {G : ℕ → Ω → ℝ} {wStar : H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hγ : γ ∈ Set.Ioc 0 1) (hη₁ : 0 < η₁) (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
    (hη_lo : ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η k ω : ℝ))
    (hy : ∀ k ∈ Finset.range (m + 1), ∀ ω, y k ω = scgProxStep φ (η k ω) (w k ω) (d k ω))
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
    (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω)) μ)
    (hIntPm : Integrable
      (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω)) μ)
    (hwStar : φ wStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)
    {g₀ : Ω → ℝ}
    (hepoch : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ + c₁ * ∫ ω, g₀ ω ∂μ + c₂) :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ ≤
      (2 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        (c₁ / ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1))) * ∫ ω, g₀ ω ∂μ +
        c₂ / ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) := by
  have hPm_ne : ∀ ω, φ (w (m + 1) ω) ≠ ⊤ := fun ω ↦
    apply_iterate_scgMomentumStep_ne_top hφ hlsc hconv (Set.Ioc_subset_Icc_self hγ) (hw0 ω)
      (fun k hk ↦ NNReal.coe_pos.1 (hη₁.trans_le (hη_lo k hk ω)))
      (fun k hk ↦ hy k hk ω) (fun k hk ↦ hw k hk ω) le_rfl
  have hmin_le : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ :=
    integral_mono (integrable_const _) hIntPm fun ω ↦ hwStar.2 (hPm_ne ω)
  have hgap : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ -
        ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ := by
    rw [integral_sub hIntP0 (integrable_const _)]; linarith
  have hden : 0 < (γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1) := by
    have hγ0 : 0 < γ := hγ.1
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    positivity
  have hsum : (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ ≤
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        c₁ * ∫ ω, g₀ ω ∂μ + c₂ := by linarith
  have hdiv := div_le_div_of_nonneg_right hsum hden.le
  have hlhs : ((γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ) /
        ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) =
      ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ := by
    field_simp [hγ.1.ne', hη₁.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hrhs : (∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        c₁ * ∫ ω, g₀ ω ∂μ + c₂) / ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) =
      (2 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        (c₁ / ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1))) * ∫ ω, g₀ ω ∂μ +
        c₂ / ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) := by
    field_simp [hγ.1.ne', hη₁.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  rw [hlhs] at hdiv; exact hdiv.trans_eq hrhs

private lemma neg_init_align {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) {v d : H} (hd : d = -v) :
    -⟪v, d⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v‖ ^ 2 := by
  have h1le : (1 : ℝ) ≤ 1 / (1 - c₂) := (one_le_div (sub_pos.2 hc₂1)).2 (by linarith)
  rw [hd, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  simpa using mul_le_mul_of_nonneg_right h1le (sq_nonneg ‖v‖)

private lemma thm1_rhs_eq {m : ℕ} {γ η₁ η₂ α βHat τ σ Δ G₀ : ℝ} (hα : 0 < α)
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hγ : 0 < γ) (hη₁ : 0 < η₁) :
    (2 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) * Δ +
        ((γ * (1 + 2 * η₂ ^ 2) * ((α * βHat ^ 2) / ((1 - βHat) ^ 2 * (1 + βHat)))) /
          ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1))) * G₀ +
        (γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2) /
          ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) =
      (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) * Δ +
        scgXi m α βHat η₁ η₂ * G₀ + scgC α βHat τ σ * scgXi m α βHat η₁ η₂ := by
  have hβm1 : βHat ≠ -1 := by linarith
  have hgap : (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) = 2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by
    have hg := scgXi_mul_gap_coeff m (η₂ := η₂) hα.ne' hβ0.ne' hβ1.ne hβm1 hη₁.ne' hγ.ne'
    rw [← hg]; ring
  have hgrad : (γ * (1 + 2 * η₂ ^ 2) * ((α * βHat ^ 2) / ((1 - βHat) ^ 2 * (1 + βHat)))) /
        ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) = scgXi m α βHat η₁ η₂ := by
    rw [scgXi_def]
    field_simp [hα.ne', hβ0.ne', sub_ne_zero.2 hβ1.ne.symm, (by linarith : 1 + βHat ≠ 0),
      hη₁.ne', hγ.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  have hnoise : (γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2) /
        ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) = scgC α βHat τ σ * scgXi m α βHat η₁ η₂ := by
    rw [mul_comm (scgC α βHat τ σ), scgXi_mul_scgC m hα.ne' hβ0.ne' hβ1.ne hβm1]
    have hsq : 1 - βHat ^ 2 ≠ 0 := by nlinarith
    field_simp [hη₁.ne', hγ.ne', hsq, (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  rw [hgap, hgrad, hnoise]

private lemma cor1_rhs_eq {m : ℕ} {γ η₁ η₂ βHat τ σ Δ G₀ : ℝ}
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hγ : 0 < γ) (hη₁ : 0 < η₁) :
    (2 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) * Δ +
        ((γ * (1 + 2 * η₂ ^ 2) * (βHat ^ 2 / (1 - βHat) ^ 2)) /
          ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1))) * G₀ +
        (γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2) /
          ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) =
      (scgXi2 m βHat η₁ η₂ * (1 - βHat) ^ 2) / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2) * Δ +
        scgXi2 m βHat η₁ η₂ * G₀ + scgC2 βHat τ σ * scgXi2 m βHat η₁ η₂ := by
  have hβm1 : βHat ≠ -1 := by linarith
  have hgap : (scgXi2 m βHat η₁ η₂ * (1 - βHat) ^ 2) / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2) =
      2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by
    have hg := scgXi2_mul_gap_coeff m (η₂ := η₂) hβ0.ne' hβ1.ne hη₁.ne' hγ.ne'
    rw [← hg]; ring
  have hgrad : (γ * (1 + 2 * η₂ ^ 2) * (βHat ^ 2 / (1 - βHat) ^ 2)) /
        ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) = scgXi2 m βHat η₁ η₂ := by
    rw [scgXi2_def]
    field_simp [hβ0.ne', sub_ne_zero.2 hβ1.ne.symm, hη₁.ne', hγ.ne',
      (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  have hnoise : (γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2) /
        ((γ * η₁ ^ 2 / 2) * ((m : ℝ) + 1)) = scgC2 βHat τ σ * scgXi2 m βHat η₁ η₂ := by
    rw [mul_comm (scgC2 βHat τ σ), scgXi2_mul_scgC2 m hβ0.ne' hβ1.ne hβm1]
    have hsq : 1 - βHat ^ 2 ≠ 0 := by nlinarith
    field_simp [hη₁.ne', hγ.ne', hsq, (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  rw [hgap, hgrad, hnoise]

private lemma eps_gap_term_le {m : ℕ} {γ η₁ η₂ α βHat Δ ε k : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hγ : 0 < γ) (hη₁ : 0 < η₁) (hε : 0 < ε)
    (hm : (2 * k) * Δ / (ε * γ * η₁ ^ 2) ≤ (m : ℝ) + 1) :
    (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) * Δ ≤ ε / k := by
  have hg := scgXi_mul_gap_coeff m (η₂ := η₂) hα.ne' hβ0.ne' hβ1.ne (by linarith) hη₁.ne' hγ.ne'
  rw [show (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
      (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) = 2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) by
    rw [← hg]; ring]
  have hmul := (div_le_iff₀ (by positivity : 0 < ε * γ * η₁ ^ 2)).1 hm
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < ((m : ℝ) + 1) * γ * η₁ ^ 2) hk]
  nlinarith

private lemma eps_grad_term_le {m : ℕ} {η₁ η₂ α βHat G₀ ε k : ℝ} (hk : 0 < k)
    (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (hη₁ : 0 < η₁) (hε : 0 < ε)
    (hm : k * (((2 + 4 * η₂ ^ 2) * α * βHat ^ 2) / (η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat))) *
      G₀ / ε ≤ (m : ℝ) + 1) :
    scgXi m α βHat η₁ η₂ * G₀ ≤ ε / k := by
  have h1m : 0 < 1 - βHat := sub_pos.2 hβ1
  have h1p : 0 < 1 + βHat := by linarith
  have hpos : 0 < η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat) := by positivity
  have hden : 0 < ((m : ℝ) + 1) * η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat) := by positivity
  have hrew : k * (((2 + 4 * η₂ ^ 2) * α * βHat ^ 2) /
      (η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat))) * G₀ =
      (k * ((2 + 4 * η₂ ^ 2) * α * βHat ^ 2 * G₀)) /
        (η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat)) := by ring
  have hmul := (div_le_iff₀ hpos).1 (hrew ▸ (div_le_iff₀ hε).1 hm)
  rw [scgXi_def, div_mul_eq_mul_div, div_le_div_iff₀ hden hk]; nlinarith

private lemma eps_noise_term_le {m : ℕ} {η₁ η₂ α βHat τ σ ε k : ℝ} (hk : 0 < k) (hα : 0 < α)
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hη₁ : 0 < η₁) (hε : 0 < ε)
    (hm : k * ((2 + 4 * η₂ ^ 2) / η₁ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) *
      σ ^ 2 / ε ≤ (m : ℝ) + 1) :
    scgC α βHat τ σ * scgXi m α βHat η₁ η₂ ≤ ε / k := by
  rw [mul_comm, scgXi_mul_scgC m hα.ne' hβ0.ne' hβ1.ne (by linarith)]
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hm) (sq_nonneg η₁)
  have hcancel : k * ((2 + 4 * η₂ ^ 2) / η₁ ^ 2) * (βHat ^ 2 / (1 - βHat ^ 2) * τ + 1 / 2) *
      σ ^ 2 * η₁ ^ 2 =
      k * (2 + 4 * η₂ ^ 2) * (βHat ^ 2 / (1 - βHat ^ 2) * τ + 1 / 2) * σ ^ 2 := by
    field_simp [hη₁.ne']
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity : 0 < ((m : ℝ) + 1) * η₁ ^ 2) hk]
  nlinarith

end PrivateHelpers

/-! ### Inner-loop convergence analysis (`Appendix C`, `Theorem 1`, and `Corollary 1`) -/

section ConvergenceAnalysis

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n b m : ℕ} {L γ η₁ βHat : ℝ}
  {f : Fin n → H → ℝ} {g : Fin n → H → H} {φ : H → EReal} {ℱ : Filtration ℕ m₀}
  {w y d v : ℕ → Ω → H} {η : ℕ → Ω → ℝ≥0} {β : ℕ → Ω → ℝ} {B : ℕ → Ω → Finset (Fin n)}
  (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
  (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
  (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
  (hβ1 : βHat < 1) (hη₁ : 0 < η₁) (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
  (hη_lo : ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η k ω : ℝ))
  (hy : ∀ k ∈ Finset.range (m + 1), ∀ ω, y k ω = scgProxStep φ (η k ω) (w k ω) (d k ω))
  (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
  (hd : ∀ k ∈ Finset.Icc 1 m, ∀ ω, d k ω = -v k ω + β k ω • d (k - 1) ω)
  (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
  (hv_step : ∀ j < m, ∀ ω,
    v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
  (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
  (hβ : ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β k ω| ≤ betaFR (v (k - 1) ω) (v k ω))
  (hv : ∀ k ∈ Finset.Icc 1 m, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - 1) ω‖ ^ 2)
  (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
  (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j))
  (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j ≤ m, MemLp (y j) 2 μ)
  (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω)) μ)
  (hIntPm : Integrable
    (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω)) μ)
  (hIntD : ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d (k - 1) ω‖ ^ 2) μ)

include hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0 hv_step hB hβ hv
  hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD

/-- Intermediate epoch Lyapunov descent inequality for the non-restarted method combining
inner-loop proximal-momentum descent, SARAH variance recursion, search-direction bounds, and
`Thm1ParamCond`. -/
theorem integral_compositeObj_epoch_le_alg1 {η₂ c₂ α τ σ : ℝ} {h : Ω → H}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat)
    (hγ : γ ∈ Set.Icc 0 1) (hParam : Thm1ParamCond n b m L γ η₂)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ)
    (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ((α * βHat ^ 2) / ((1 - βHat) ^ 2 * (1 + βHat))) *
          ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by
  have hIntY := integrable_norm_y_sub_w_sq hw0_L2 hy_L2 hw
  have hIntV := integrable_norm_grad_sub_sarah_sq hSmooth hw0_L2 hy_L2 hw hB hv0 hv_step
  have hInner := integral_compositeObj_finiteSumObj_inner_loop_le_alg1 hSmooth hφ hlsc hconv hγ
    hη₁ hw0 hη_lo hη_hi hy hw hIntP0 hIntPm hIntG hIntY hd0 hd
    (abs_beta_le_of_bounded hβ0 hβ hv) hσ hIntD hIntV hIntH
  have hcDir : 0 ≤ α / ((1 - βHat) ^ 2 * (1 + βHat)) := by
    have hα0 : 0 ≤ α := by
      have := phiAux_pos (by linarith : -1 < c₂) hc₂1; linarith
    exact div_nonneg hα0 (mul_nonneg (sq_nonneg _) (by linarith))
  have hepoch := epoch_lyapunov_of_inner_and_dir_coeff hb1 hbn hn2 hSmooth hc₂0 hc₂1 hα hβ0 hβ1
    hγ.1 hcDir (sum_dirBoundCoeff_le_full hc₂0 hc₂1 hα hβ0 hβ1 m) hParam hw hd hv0 hv_step hB
    hβ hv hwolfe hinit hdev hw_meas hv_meas hw0_L2 hy_L2 hIntD hInner
  simpa only [show α / ((1 - βHat) ^ 2 * (1 + βHat)) * βHat ^ 2 =
    (α * βHat ^ 2) / ((1 - βHat) ^ 2 * (1 + βHat)) by ring] using hepoch

/-- Intermediate epoch Lyapunov descent inequality for the deterministic-restart method
(`d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω)`), without bounded estimator deviation assumptions. -/
theorem integral_compositeObj_epoch_le_alg2 {η₂ c₂ α : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat)
    (hγ : γ ∈ Set.Icc 0 1) (hParam : Thm1ParamCond n b m L γ η₂)
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
    (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω))
    (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ) :
    ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ -
        (γ * η₁ ^ 2 / 2) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ((α * βHat ^ 2) / ((1 - βHat) ^ 2 * (1 + βHat))) *
          ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  have hdev_zero : (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) = 0 := by
    ext ω; simp [hd0 ω, hv0 ω]
  have hepoch := integral_compositeObj_epoch_le_alg1 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0
    hη_lo hy hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD
    (τ := 0) (σ := 0) (h := fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω)) hc₂0 hc₂1 hα hβ0 hγ hParam
    hη_hi hd0 hwolfe (fun ω ↦ neg_init_align hc₂0 hc₂1 (by rw [hd0 ω, hv0 ω]))
    (by rw [hdev_zero]; simp) (by simp) hIntG (by simp)
  simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using hepoch

section Thm1Alg1

variable {η₂ c₂ α τ σ : ℝ} {h : Ω → H} {wStar : H}
  (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat)
  (hγ : γ ∈ Set.Ioc 0 1) (hParam : Thm1ParamCond n b m L γ η₂)
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
  (hd0 : ∀ ω, d 0 ω = -h ω)
  (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
  (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
  (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
  (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ)
  (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2) μ)
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)

include hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar

/-- Sublinear inner-loop convergence bound for the non-restarted stochastic conjugate gradient
method in terms of the uniform inner-iterate average of squared gradient mappings. -/
theorem theorem1_alg1 :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        scgC α βHat τ σ * scgXi m α βHat η₁ η₂ := by
  have hepoch := integral_compositeObj_epoch_le_alg1 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0
    hη_lo hy hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0
    hc₂1 hα hβ0.le (Set.Ioc_subset_Icc_self hγ) hParam hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH
  have havg := avg_gradMapping_le_of_epoch hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm
    hwStar hepoch
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  exact havg.trans_eq (thm1_rhs_eq hα0 hβ0 hβ1 hγ.1 hη₁)

/-- Product-measure expectation form of the inner-loop convergence bound for the non-restarted
method over the uniform inner-iterate distribution
`μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))`. -/
theorem theorem1_alg1_uniform :
    ∫ p : Ω × Fin (m + 1),
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η (p.2 : ℕ) p.1) (w (p.2 : ℕ) p.1)‖ ^ 2
        ∂(μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))) ≤
      (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        scgC α βHat τ σ * scgXi m α βHat η₁ η₂ := by
  rw [ProbabilityTheory.integral_prod_uniformFinMeasure (by omega : 1 ≤ m + 1)
    (fun k hk ↦ hIntG k (Finset.mem_range.2 hk)), Nat.cast_add, Nat.cast_one]
  exact theorem1_alg1 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0 hv_step
    hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi
    hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar

end Thm1Alg1

section Thm1Alg1Upper

variable {η₂ : ℝ≥0} {c₂ α τ σ : ℝ} {h : Ω → H} {wStar : H}
  (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat)
  (hγ : γ ∈ Set.Ioc 0 1) (hParam : Thm1ParamCond n b m L γ (η₂ : ℝ))
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂)
  (hd0 : ∀ ω, d 0 ω = -h ω)
  (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
  (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
  (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
  (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2) μ)
  (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2) μ)
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)

include hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar

/-- Fixed-threshold gradient-mapping form of the inner-loop convergence bound for the
non-restarted method with `gradMapping` evaluated at `η₂`. -/
theorem theorem1_alg1_gradMapping_upper :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2 ∂μ ≤
      (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ (η₂ : ℝ) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        scgC α βHat τ σ * scgXi m α βHat η₁ (η₂ : ℝ) := by
  have hIntY := integrable_norm_y_sub_w_sq hw0_L2 hy_L2 hw
  have hIntV := integrable_norm_grad_sub_sarah_sq hSmooth hw0_L2 hy_L2 hw hB hv0 hv_step
  have hInner := integral_compositeObj_inner_loop_le_alg1_gradMapping_upper
    (hasLipschitzGrad_finiteSumObj_of_avgSmooth hSmooth) hφ hlsc hconv (Set.Ioc_subset_Icc_self hγ)
    hη₁ hw0 hη_lo hy hw hIntP0 hIntPm hIntY hη_hi hd0 hd (abs_beta_le_of_bounded hβ0.le hβ hv)
    hσ hIntG hIntD hIntV hIntH
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  have hepoch := epoch_lyapunov_of_inner_and_dir_coeff hb1 hbn hn2 hSmooth hc₂0 hc₂1 hα hβ0.le hβ1
    hγ.1.le (div_nonneg hα0.le (mul_nonneg (sq_nonneg _) (by linarith)))
    (sum_dirBoundCoeff_le_full hc₂0 hc₂1 hα hβ0.le hβ1 m) hParam hw hd hv0 hv_step
    hB hβ hv hwolfe hinit hdev hw_meas hv_meas hw0_L2 hy_L2 hIntD hInner
  rw [show α / ((1 - βHat) ^ 2 * (1 + βHat)) * βHat ^ 2 =
    (α * βHat ^ 2) / ((1 - βHat) ^ 2 * (1 + βHat)) by ring] at hepoch
  have havg := avg_gradMapping_le_of_epoch hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm
    hwStar hepoch
  exact havg.trans_eq (thm1_rhs_eq hα0 hβ0 hβ1 hγ.1 hη₁)

/-- Fixed-threshold product-measure expectation form of the inner-loop convergence bound for the
non-restarted method over `μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))`. -/
theorem theorem1_alg1_gradMapping_upper_uniform :
    ∫ p : Ω × Fin (m + 1),
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w (p.2 : ℕ) p.1)‖ ^ 2
        ∂(μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))) ≤
      (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ (η₂ : ℝ) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        scgC α βHat τ σ * scgXi m α βHat η₁ (η₂ : ℝ) := by
  rw [ProbabilityTheory.integral_prod_uniformFinMeasure (by omega : 1 ≤ m + 1)
    (fun k hk ↦ hIntG k (Finset.mem_range.2 hk)), Nat.cast_add, Nat.cast_one]
  exact theorem1_alg1_gradMapping_upper hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy
    hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂1 hα hβ0
    hγ hParam hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar

/-- Single-epoch `ε`-stationarity (`IsEpsOptimal`) of the uniformly sampled inner iterate for the
non-restarted method when each of the three convergence-bound terms is at most `ε / 3`. -/
theorem isEpsOptimal_alg1_of_le {ε : ℝ} (hε : 0 < ε)
    (ht1 : (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ ≤ ε / 3)
    (ht2 : scgXi m α βHat η₁ (η₂ : ℝ) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ ≤ ε / 3)
    (ht3 : scgC α βHat τ σ * scgXi m α βHat η₁ (η₂ : ℝ) ≤ ε / 3) :
    IsEpsOptimal (μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega)))
      (TauCeti.finiteSumGrad g) φ η₂ (fun p : Ω × Fin (m + 1) ↦ w (p.2 : ℕ) p.1) ε := by
  have hbound := theorem1_alg1_gradMapping_upper_uniform hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁
    hw0 hη_lo hy hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0
    hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar
  exact isEpsOptimal_iff.2 ⟨hε, hbound.trans (by linarith)⟩

/-- Single-epoch `ε`-stationarity (`IsEpsOptimal`) of the uniformly sampled inner iterate for the
non-restarted method from explicit `O(1 / ε)` lower bounds on `(m : ℝ) + 1`. -/
theorem isEpsOptimal_alg1_of_epoch_ge {ε : ℝ} (hε : 0 < ε)
    (hm1 : 6 * (∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ) / (ε * γ * η₁ ^ 2) ≤
      (m : ℝ) + 1)
    (hm2 : 3 * (((2 + 4 * (η₂ : ℝ) ^ 2) * α * βHat ^ 2) /
        (η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat))) *
      (∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ) / ε ≤ (m : ℝ) + 1)
    (hm3 : 3 * ((2 + 4 * (η₂ : ℝ) ^ 2) / η₁ ^ 2) *
        ((βHat ^ 2 / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 / ε ≤ (m : ℝ) + 1) :
    IsEpsOptimal (μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega)))
      (TauCeti.finiteSumGrad g) φ η₂ (fun p : Ω × Fin (m + 1) ↦ w (p.2 : ℕ) p.1) ε := by
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  exact isEpsOptimal_alg1_of_le hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0
    hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂1 hα hβ0 hγ hParam
    hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar hε
    (eps_gap_term_le (by norm_num) hα0 hβ0 hβ1 hγ.1 hη₁ hε (by linarith [hm1]))
    (eps_grad_term_le (by norm_num) hβ0.le hβ1 hη₁ hε hm2)
    (eps_noise_term_le (by norm_num) hα0 hβ0 hβ1 hη₁ hε hm3)

end Thm1Alg1Upper

section Thm1Alg2

variable {η₂ c₂ α : ℝ} {wStar : H}
  (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat)
  (hγ : γ ∈ Set.Ioc 0 1) (hParam : Thm1ParamCond n b m L γ η₂)
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
  (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω))
  (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ)
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)

include hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe hIntG hwStar

/-- Sublinear inner-loop convergence bound for the deterministic-restart method
(`d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω)`), requiring no bounded-deviation assumption. -/
theorem theorem1_alg2 :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  have hdev_zero : (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) = 0 := by
    ext ω; simp [hd0 ω, hv0 ω]
  have h1 := theorem1_alg1 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0
    hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD (τ := 0) (σ := 0)
    (h := fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω)) hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe
    (fun ω ↦ neg_init_align hc₂0 hc₂1 (by rw [hd0 ω, hv0 ω])) (by rw [hdev_zero]; simp) (by simp)
    hIntG (by simp) hwStar
  simpa only [scgC_def, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] using h1

/-- Product-measure expectation form of the inner-loop convergence bound for the
deterministic-restart method over
`μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))`. -/
theorem theorem1_alg2_uniform :
    ∫ p : Ω × Fin (m + 1),
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η (p.2 : ℕ) p.1) (w (p.2 : ℕ) p.1)‖ ^ 2
        ∂(μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))) ≤
      (scgXi m α βHat η₁ η₂ * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  rw [ProbabilityTheory.integral_prod_uniformFinMeasure (by omega : 1 ≤ m + 1)
    (fun k hk ↦ hIntG k (Finset.mem_range.2 hk)), Nat.cast_add, Nat.cast_one]
  exact theorem1_alg2 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0 hv_step
    hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi
    hd0 hwolfe hIntG hwStar

end Thm1Alg2

section Thm1Alg2Upper

variable {η₂ : ℝ≥0} {c₂ α : ℝ} {wStar : H}
  (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat)
  (hγ : γ ∈ Set.Ioc 0 1) (hParam : Thm1ParamCond n b m L γ (η₂ : ℝ))
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂)
  (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω))
  (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2) μ)
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)

include hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe hIntG hwStar

/-- Fixed-threshold gradient-mapping form of the inner-loop convergence bound for the
deterministic-restart method with `gradMapping` evaluated at `η₂`. -/
theorem theorem1_alg2_gradMapping_upper :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2 ∂μ ≤
      (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ (η₂ : ℝ) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  have hdev_zero : (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) = 0 := by
    ext ω; simp [hd0 ω, hv0 ω]
  have h1 := theorem1_alg1_gradMapping_upper hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo
    hy hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD (τ := 0)
    (σ := 0) (h := fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω)) hc₂0 hc₂1 hα hβ0 hγ hParam hη_hi hd0
    hwolfe (fun ω ↦ neg_init_align hc₂0 hc₂1 (by rw [hd0 ω, hv0 ω])) (by rw [hdev_zero]; simp)
    (by simp) hIntG (by simp) hwStar
  simpa only [scgC_def, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] using h1

/-- Fixed-threshold product-measure expectation form of the inner-loop convergence bound for the
deterministic-restart method over
`μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))`. -/
theorem theorem1_alg2_gradMapping_upper_uniform :
    ∫ p : Ω × Fin (m + 1),
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w (p.2 : ℕ) p.1)‖ ^ 2
        ∂(μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))) ≤
      (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi m α βHat η₁ (η₂ : ℝ) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  rw [ProbabilityTheory.integral_prod_uniformFinMeasure (by omega : 1 ≤ m + 1)
    (fun k hk ↦ hIntG k (Finset.mem_range.2 hk)), Nat.cast_add, Nat.cast_one]
  exact theorem1_alg2_gradMapping_upper hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy
    hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂1 hα hβ0
    hγ hParam hη_hi hd0 hwolfe hIntG hwStar

/-- Single-epoch `ε`-stationarity (`IsEpsOptimal`) of the uniformly sampled inner iterate for the
deterministic-restart method when both terms of the convergence bound are at most `ε / 2`. -/
theorem isEpsOptimal_alg2_of_le {ε : ℝ} (hε : 0 < ε)
    (ht1 : (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ ≤ ε / 2)
    (ht2 : scgXi m α βHat η₁ (η₂ : ℝ) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ ≤ ε / 2) :
    IsEpsOptimal (μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega)))
      (TauCeti.finiteSumGrad g) φ η₂ (fun p : Ω × Fin (m + 1) ↦ w (p.2 : ℕ) p.1) ε := by
  have hbound := theorem1_alg2_gradMapping_upper_uniform hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁
    hw0 hη_lo hy hw hd hv0 hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0
    hc₂1 hα hβ0 hγ hParam hη_hi hd0 hwolfe hIntG hwStar
  exact isEpsOptimal_iff.2 ⟨hε, hbound.trans (by linarith)⟩

/-- Single-epoch `ε`-stationarity (`IsEpsOptimal`) of the uniformly sampled inner iterate for the
deterministic-restart method from explicit `O(1 / ε)` lower bounds on `(m : ℝ) + 1`. -/
theorem isEpsOptimal_alg2_of_epoch_ge {ε : ℝ} (hε : 0 < ε)
    (hm1 : 4 * (∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ) / (ε * γ * η₁ ^ 2) ≤
      (m : ℝ) + 1)
    (hm2 : 2 * (((2 + 4 * (η₂ : ℝ) ^ 2) * α * βHat ^ 2) /
        (η₁ ^ 2 * (1 - βHat) ^ 2 * (1 + βHat))) *
      (∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ) / ε ≤ (m : ℝ) + 1) :
    IsEpsOptimal (μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega)))
      (TauCeti.finiteSumGrad g) φ η₂ (fun p : Ω × Fin (m + 1) ↦ w (p.2 : ℕ) p.1) ε := by
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  exact isEpsOptimal_alg2_of_le hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0
    hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂1 hα hβ0 hγ hParam
    hη_hi hd0 hwolfe hIntG hwStar hε
    (eps_gap_term_le (by norm_num) hα0 hβ0 hβ1 hγ.1 hη₁ hε (by linarith [hm1]))
    (eps_grad_term_le (by norm_num) hβ0.le hβ1 hη₁ hε hm2)

end Thm1Alg2Upper

section Cor1Alg1

variable {η₂ c₂ τ σ : ℝ} {h : Ω → H} {wStar : H}
  (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ ≤ 1 / 3) (hβ0 : 0 < βHat)
  (hγ : γ ∈ Set.Ioc 0 1) (hParam : Thm1ParamCond n b m L γ η₂)
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
  (hd0 : ∀ ω, d 0 ω = -h ω)
  (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
  (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
  (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
  (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ)
  (hIntH : Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2) μ)
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)

include hc₂0 hc₂ hβ0 hγ hParam hη_hi hd0 hwolfe hinit hdev hσ hIntG hIntH hwStar

/-- Sharpened inner-loop convergence bound for the non-restarted method when `0 ≤ c₂ ≤ 1 / 3`
(covering `c₂ ∈ (0, 1 / 5)`), setting `α = 2` and eliminating a `(1 + βHat) / 2` factor. -/
theorem corollary1_alg1 :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      (scgXi2 m βHat η₁ η₂ * (1 - βHat) ^ 2) / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi2 m βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        scgC2 βHat τ σ * scgXi2 m βHat η₁ η₂ := by
  have hc₂1 : c₂ < 1 := by linarith
  have hIntY := integrable_norm_y_sub_w_sq hw0_L2 hy_L2 hw
  have hIntV := integrable_norm_grad_sub_sarah_sq hSmooth hw0_L2 hy_L2 hw hB hv0 hv_step
  have hInner := integral_compositeObj_finiteSumObj_inner_loop_le_alg1 hSmooth hφ hlsc hconv
    (Set.Ioc_subset_Icc_self hγ) hη₁ hw0 hη_lo hη_hi hy hw hIntP0 hIntPm hIntG hIntY hd0 hd
    (abs_beta_le_of_bounded hβ0.le hβ hv) hσ hIntD hIntV hIntH
  have hepoch := epoch_lyapunov_of_inner_and_dir_coeff hb1 hbn hn2 hSmooth hc₂0 hc₂1
    (phiAux_le_two_of_le_third hc₂) hβ0.le hβ1 hγ.1.le (div_nonneg zero_le_one (sq_nonneg _))
    (sum_dirBoundCoeff_two_le hβ0.le hβ1 m) hParam hw hd hv0 hv_step hB hβ hv hwolfe hinit hdev
    hw_meas hv_meas hw0_L2 hy_L2 hIntD hInner
  rw [show 1 / (1 - βHat) ^ 2 * βHat ^ 2 = βHat ^ 2 / (1 - βHat) ^ 2 by ring] at hepoch
  have havg := avg_gradMapping_le_of_epoch hφ hlsc hconv hγ hη₁ hw0 hη_lo hy hw hIntP0 hIntPm
    hwStar hepoch
  exact havg.trans_eq (cor1_rhs_eq hβ0 hβ1 hγ.1 hη₁)

/-- Product-measure expectation form of the sharpened `0 ≤ c₂ ≤ 1 / 3` convergence bound for the
non-restarted method over `μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))`. -/
theorem corollary1_alg1_uniform :
    ∫ p : Ω × Fin (m + 1),
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η (p.2 : ℕ) p.1) (w (p.2 : ℕ) p.1)‖ ^ 2
        ∂(μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))) ≤
      (scgXi2 m βHat η₁ η₂ * (1 - βHat) ^ 2) / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi2 m βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        scgC2 βHat τ σ * scgXi2 m βHat η₁ η₂ := by
  rw [ProbabilityTheory.integral_prod_uniformFinMeasure (by omega : 1 ≤ m + 1)
    (fun k hk ↦ hIntG k (Finset.mem_range.2 hk)), Nat.cast_add, Nat.cast_one]
  exact corollary1_alg1 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0 hv_step
    hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂ hβ0 hγ hParam hη_hi hd0
    hwolfe hinit hdev hσ hIntG hIntH hwStar

end Cor1Alg1

section Cor1Alg2

variable {η₂ c₂ : ℝ} {wStar : H}
  (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ ≤ 1 / 3) (hβ0 : 0 < βHat)
  (hγ : γ ∈ Set.Ioc 0 1) (hParam : Thm1ParamCond n b m L γ η₂)
  (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
  (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω))
  (hwolfe : ∀ k < m, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ)
  (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ)
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)

include hc₂0 hc₂ hβ0 hγ hParam hη_hi hd0 hwolfe hIntG hwStar

/-- Sharpened inner-loop convergence bound for the deterministic-restart method when
`0 ≤ c₂ ≤ 1 / 3` (covering `c₂ ∈ (0, 1 / 5)`). -/
theorem corollary1_alg2 :
    ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      (scgXi2 m βHat η₁ η₂ * (1 - βHat) ^ 2) / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi2 m βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  have hc₂1 : c₂ < 1 := by linarith
  have hdev_zero : (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) = 0 := by
    ext ω; simp [hd0 ω, hv0 ω]
  have h1 := corollary1_alg1 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0
    hv_step hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD (τ := 0) (σ := 0)
    (h := fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω)) hc₂0 hc₂ hβ0 hγ hParam hη_hi hd0 hwolfe
    (fun ω ↦ neg_init_align hc₂0 hc₂1 (by rw [hd0 ω, hv0 ω])) (by rw [hdev_zero]; simp) (by simp)
    hIntG (by simp) hwStar
  simpa only [scgC2_def, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] using h1

/-- Product-measure expectation form of the sharpened `0 ≤ c₂ ≤ 1 / 3` convergence bound for the
deterministic-restart method over
`μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))`. -/
theorem corollary1_alg2_uniform :
    ∫ p : Ω × Fin (m + 1),
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η (p.2 : ℕ) p.1) (w (p.2 : ℕ) p.1)‖ ^ 2
        ∂(μ.prod (ProbabilityTheory.uniformFinMeasure (m + 1) (by omega))) ≤
      (scgXi2 m βHat η₁ η₂ * (1 - βHat) ^ 2) / (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
        scgXi2 m βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  rw [ProbabilityTheory.integral_prod_uniformFinMeasure (by omega : 1 ≤ m + 1)
    (fun k hk ↦ hIntG k (Finset.mem_range.2 hk)), Nat.cast_add, Nat.cast_one]
  exact corollary1_alg2 hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1 hη₁ hw0 hη_lo hy hw hd hv0 hv_step
    hB hβ hv hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hc₂0 hc₂ hβ0 hγ hParam hη_hi hd0
    hwolfe hIntG hwStar

end Cor1Alg2

end ConvergenceAnalysis

end Papers.arxiv_2310_13251

end

end

