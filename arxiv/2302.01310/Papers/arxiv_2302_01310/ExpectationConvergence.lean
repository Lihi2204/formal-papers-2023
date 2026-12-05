module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01310.AcquisitionLemmas

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Almost-Sure Uniform Convergence of C-MOKG Under Expectation Over Scalarizations

Formalization of `thm:app-cmokg-e-unif-zero` (`paper.tex` lines 1235–1294) from Buckingham,
Rojas Gonzalez, and Branke (arXiv:2302.01310v3):

1. `tendsto_supCmokgExpAt_zero_ae`: Under an `η`-quasi-SUR sequential design for
   expectation-over-scalarizations C-MOKG, the uniform supremum
   `sup_{x ∈ X, m ∈ [M]} ᾱ_{C-MOKG}^n(x, m; c)` converges to `0` almost surely as `n → ∞`.
2. `tendsto_supCmokgAt_zero_ae_of_expectation`: Consequently, for every preference vector
   `λ ∈ Optimization.stdSimplex (Fin M)`, the uniform supremum
   `sup_{x ∈ X, m ∈ [M]} α_{C-MOKG}^n(x, m; λ, c)` converges to `0` almost surely as `n → ∞`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

section Helpers

private lemma integrable_cmokgAt_of_lipschitz {X Ω : Type*} {M : ℕ}
    [MetricSpace X] [Nonempty X]
    {ρ : Measure (EuclideanSpace ℝ (Fin M))} [IsProbabilityMeasure ρ]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    {σ c : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hc : ∀ m, 0 < c m) (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    {n : ℕ} {ω : Ω} {x : X} {m : Fin M} {B : ℝ} (hB : 0 ≤ B)
    (hlip : ∀ lam₁ lam₂ : EuclideanSpace ℝ (Fin M),
      |cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam₁ -
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam₂| ≤
      (2 / c m) * ‖lam₁ - lam₂‖ * B) :
    Integrable (fun lam ↦ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam) ρ := by
  let L : ℝ := (2 / c m) * B
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (by norm_num) (hc m).le) hB
  have hcont : Continuous
      (fun lam ↦ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam) :=
    (LipschitzWith.of_dist_le' (K := L.toNNReal) fun u v ↦ by
      have h := hlip u v
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
      dsimp only [L]
      linarith).continuous
  have hzero : cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m 0 = 0 := by
    rw [cmokgAt_def, cmokgOf_def, mokgOf_def]
    have h0 : ∀ g : X → EuclideanSpace ℝ (Fin M), maxScalarized g 0 = 0 := fun g ↦ by
      rw [maxScalarized_def]; simp [linearScalarize_apply]
    simp [h0]
  refine (integrable_const L).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hρ_supp] with lam hlam_s
  have hbd := hlip lam 0
  rw [hzero, sub_zero, sub_zero] at hbd
  rw [Real.norm_eq_abs]
  calc |cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam|
      ≤ L * ‖lam‖ := by dsimp only [L]; linarith
    _ ≤ L := mul_le_of_le_one_right hL (norm_le_one_of_mem_stdSimplex hlam_s)

private lemma tendsto_of_lintegral_tsum_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ} (hnn : ∀ n ω, 0 ≤ Δ n ω)
    (hint : ∀ n, Integrable (Δ n) P)
    {C : ℝ} (hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∫ ω, Δ n ω ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Δ n ω) atTop (𝓝 0) := by
  have htsum_int_le : (∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (Δ n ω) ∂P) ≤ ENNReal.ofReal C := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hfin : ∀ n, ∫⁻ ω, ENNReal.ofReal (Δ n ω) ∂P = ENNReal.ofReal (∫ ω, Δ n ω ∂P) := fun n ↦
      (ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ (hnn n))).symm
    simp_rw [hfin]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ integral_nonneg (hnn n)]
    exact ENNReal.ofReal_le_ofReal (hsum N)
  have hlint_lt : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Δ n ω) ∂P) < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hint n).aemeasurable.ennreal_ofReal]
    exact htsum_int_le.trans_lt ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ ω ∂P, (∑' n : ℕ, ENNReal.ofReal (Δ n ω)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦ (hint n).aemeasurable.ennreal_ofReal) hlint_lt.ne
  filter_upwards [hae_lt] with ω hω
  have hsumm : Summable fun n ↦ (ENNReal.ofReal (Δ n ω)).toReal :=
    ENNReal.summable_toReal hω.ne
  refine hsumm.tendsto_atTop_zero.congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (hnn n ω)

private lemma exists_pos_bound_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) : ∃ B : ℝ, 0 < B ∧ ∀ n, u n ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 one_pos
  have htail : ∀ n ≥ N, u n ≤ |L| + 1 := fun n hn ↦ by
    have hdist : |u n - L| < 1 := by simpa [Real.dist_eq] using hN n hn
    linarith [(abs_lt.mp hdist).2, le_abs_self L]
  let B₀ : ℝ := max (|L| + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ u)
  refine ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans
      (Finset.le_sup' u (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (htail n (Nat.le_of_not_ge hn))
      (le_trans (le_max_left _ _) (le_max_left _ _))

end Helpers

section ExpectationConvergence

variable {X Ω : Type*} {M : ℕ}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [NeZero M] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure (EuclideanSpace ℝ (Fin M))} [IsProbabilityMeasure ρ]
  {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
  {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
  {σ c : Fin M → ℝ}
  {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
  {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M} {η : ℕ → ℝ}

/-- First half of `thm:app-cmokg-e-unif-zero` (`paper.tex` lines 1243–1267): under an
`η`-quasi-SUR sequential design for expectation-over-scalarizations C-MOKG, the uniform supremum
`sup_{x ∈ X, m ∈ [M]} ᾱ_{C-MOKG}^n(x, m; c)` converges to `0` almost surely as `n → ∞`. -/
theorem tendsto_supCmokgExpAt_zero_ae
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hc : ∀ m, 0 < c m) (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hlam_meas : ∀ k, Measurable (lamSeq k)) (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurExpectation P ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule η) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω)
      atTop (𝓝 0) := by
  obtain ⟨_, hη_zero, hsur_ae⟩ := (isQuasiSurExpectation_iff P ρ f μ₀ K₀ σ c lamSeq εSeq xRule
    mRule η).1 hsur
  let Δbar : ℕ → Ω → ℝ := fun n ω ↦
    c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) *
      cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
        (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (mRule n (histVal f lamSeq εSeq xRule mRule n ω))
  let Hbar : ℕ → Ω → ℝ := fun n ω ↦
    residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω
  have hΔ_nn : ∀ n ω, 0 ≤ Δbar n ω := fun n ω ↦
    mul_nonneg (hc _).le
      (cmokgExpAt_nonneg (f := f) ρ hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω _ _)
  have hH_int : ∀ n, Integrable (Hbar n) P := fun n ↦
    integrable_residUncertExpAt hf hgp hlam_meas hε_meas hx hm hμ₀ hK₀ hε_law hf_indep_lam
      hε_indep hρ_supp n
  have hH_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Hbar n ω := fun n ↦
    residUncertExpAt_nonneg_ae (ρ := ρ) hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam
      hε_indep n
  have hΔ_eq : ∀ n, Δbar n =ᵐ[P] fun ω ↦
      Hbar n ω - P[Hbar (n + 1) | obsFiltration hf hlam_meas hε_meas hx hm n] ω := fun n ↦
    cmokgExpAt_next_ae_eq_sub_condExp_residUncertExp hf hgp hlam_meas hε_meas hx hm hμ₀ hK₀
      hε_law hf_indep_lam hε_indep hρ_supp hc n
  have hΔ_int : ∀ n, Integrable (Δbar n) P := fun n ↦
    ((hH_int n).sub integrable_condExp).congr (hΔ_eq n).symm
  have hΔ_integral : ∀ n, ∫ ω, Δbar n ω ∂P = (∫ ω, Hbar n ω ∂P) - ∫ ω, Hbar (n + 1) ω ∂P := by
    intro n
    rw [integral_congr_ae (hΔ_eq n), integral_sub (hH_int n) integrable_condExp,
      integral_condExp ((obsFiltration hf hlam_meas hε_meas hx hm).le n)]
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∫ ω, Δbar n ω ∂P ≤ ∫ ω, Hbar 0 ω ∂P := by
    intro N
    have htele : ∑ n ∈ Finset.range N, ∫ ω, Δbar n ω ∂P =
        (∫ ω, Hbar 0 ω ∂P) - ∫ ω, Hbar N ω ∂P := by
      induction N with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih, hΔ_integral k]
          ring
    rw [htele]
    linarith [integral_nonneg_of_ae (hH_nn N)]
  have hΔ_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Δbar n ω) atTop (𝓝 0) :=
    tendsto_of_lintegral_tsum_lt_top hΔ_nn hΔ_int hsum_le
  have hsur_all : ∀ᵐ ω ∂P, ∀ n,
      supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω - η n <
        cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) :=
    ae_all_iff.mpr hsur_ae
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcMin_pos : 0 < cMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun m _ ↦ hc m
  have hcMin_le : ∀ m : Fin M, cMin ≤ c m := fun m ↦
    Finset.inf'_le c (Finset.mem_univ m)
  filter_upwards [hΔ_zero, hsur_all] with ω hω_Δ hω_sur
  have hupper : Tendsto (fun n ↦ Δbar n ω / cMin + η n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Δbar n ω / cMin) atTop (𝓝 (0 / cMin)) := hω_Δ.div_const cMin
    simpa [zero_div, add_zero] using h1.add hη_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [supCmokgExpAt_def]
    exact Real.iSup_nonneg fun p ↦
      cmokgExpAt_nonneg (f := f) ρ hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω p.1 p.2
  · have hq := hω_sur n
    have hcm_ge : cMin ≤ c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) := hcMin_le _
    have hdiv :
        cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) ≤ Δbar n ω / cMin := by
      have hα_nn : 0 ≤ cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) :=
        cmokgExpAt_nonneg (f := f) ρ hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω _ _
      rw [le_div_iff₀ hcMin_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hcm_ge hα_nn
    linarith

/-- Full statement of `thm:app-cmokg-e-unif-zero` (`paper.tex` lines 1235–1294): under an
`η`-quasi-SUR sequential design for expectation-over-scalarizations C-MOKG, if the preference
distribution `ρ` is supported on `Optimization.stdSimplex (Fin M)` and assigns positive mass to
every nonempty relative open ball on the simplex, then for every `λ ∈ Optimization.stdSimplex
(Fin M)`, `sup_{x ∈ X, m ∈ [M]} α_{C-MOKG}^n(x, m; λ, c) → 0` almost surely as `n → ∞`. -/
theorem tendsto_supCmokgAt_zero_ae_of_expectation
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hc : ∀ m, 0 < c m) (hρ_supp : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    (hρ_pos : ∀ lam ∈ Optimization.stdSimplex (Fin M), ∀ r > 0,
      0 < ρ (Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)))
    (hlam_meas : ∀ k, Measurable (lamSeq k)) (hε_meas : ∀ k, Measurable (εSeq k))
    (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
    (hε_indep : ∀ n, IndepFun
      (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
    (hsur : IsQuasiSurExpectation P ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule η)
    {lam : EuclideanSpace ℝ (Fin M)} (hlam : lam ∈ Optimization.stdSimplex (Fin M)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam)
      atTop (𝓝 0) := by
  let ℱ := obsFiltration hf hlam_meas hε_meas hx hm
  have hsupExp_zero := tendsto_supCmokgExpAt_zero_ae hμ₀ hK₀ hf hgp hc hρ_supp hlam_meas hε_meas
    hε_law hx hm hf_indep_lam hε_indep hsur
  have hlevy : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω) atTop
        (𝓝 (P[fun ω' ↦ ‖f ω'‖ | ⨆ n, ℱ n] ω)) :=
    tendsto_ae_condExp (ℱ := ℱ) (fun ω' ↦ ‖f ω'‖)
  have hnorm_nn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
    ae_all_iff.mpr fun n ↦ condExp_nonneg (ae_of_all _ fun ω' ↦ norm_nonneg (f ω'))
  have hlip_all : ∀ᵐ ω ∂P, ∀ n (x : X) (m : Fin M) (lam₁ lam₂ : EuclideanSpace ℝ (Fin M)),
      |cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam₁ -
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam₂| ≤
      (2 / c m) * ‖lam₁ - lam₂‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
    ae_all_iff.mpr fun n ↦
      abs_cmokgAt_sub_le_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep hc n
  have hbdd_exp : ∀ᵐ ω ∂P, ∀ n,
      BddAbove (Set.range fun p : X × Fin M ↦
        cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2) :=
    ae_all_iff.mpr fun n ↦
      bddAbove_range_cmokgExpAt_ae hf hgp hlam_meas hε_meas hx hm hε_law hf_indep_lam hε_indep
        hρ_supp hc n
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcMin_pos : 0 < cMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun m _ ↦ hc m
  have hcMin_le : ∀ m : Fin M, cMin ≤ c m := fun m ↦
    Finset.inf'_le c (Finset.mem_univ m)
  filter_upwards [hsupExp_zero, hlevy, hnorm_nn, hlip_all, hbdd_exp] with
    ω hω_exp hω_levy hω_nn hω_lip hω_bdd
  obtain ⟨B, hB_pos, hB_le⟩ := exists_pos_bound_of_tendsto hω_levy
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let r : ℝ := (δ / 2) / ((2 / cMin) * B + 1)
  have hr_pos : 0 < r := by positivity
  let S : Set (EuclideanSpace ℝ (Fin M)) := Metric.ball lam r ∩ Optimization.stdSimplex (Fin M)
  have hS_pos_enn : 0 < ρ S := hρ_pos lam hlam r hr_pos
  have hpS_pos : 0 < (ρ S).toReal := ENNReal.toReal_pos hS_pos_enn.ne' (measure_ne_top ρ S)
  have hmul_r_lt : (2 / cMin) * r * B < δ / 2 := by
    have hden_pos : 0 < (2 / cMin) * B + 1 := by positivity
    have hcoeff_lt : (2 / cMin) * B < (2 / cMin) * B + 1 := lt_add_one _
    calc (2 / cMin) * r * B
        = ((2 / cMin) * B) * ((δ / 2) / ((2 / cMin) * B + 1)) := by dsimp only [r]; ring
      _ < ((2 / cMin) * B + 1) * ((δ / 2) / ((2 / cMin) * B + 1)) :=
          mul_lt_mul_of_pos_right hcoeff_lt (div_pos (half_pos hδ) hden_pos)
      _ = δ / 2 := mul_div_cancel₀ (δ / 2) hden_pos.ne'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω_exp ((ρ S).toReal * (δ / 2))
    (mul_pos hpS_pos (half_pos hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsup_nn : 0 ≤ supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam := by
    rw [supCmokgAt_def]
    exact Real.iSup_nonneg fun p ↦
      cmokgAt_nonneg (f := f) hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω p.1 p.2 lam
  have hsupExp_lt :
      supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω < (ρ S).toReal * (δ / 2) := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hpoint_lt : ∀ p : X × Fin M,
      cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam < δ := by
    intro ⟨x, m⟩
    by_contra hge
    push Not at hge
    have hα_int : Integrable
        (fun lam' ↦ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam') ρ :=
      integrable_cmokgAt_of_lipschitz hc hρ_supp (hω_nn n) (hω_lip n x m)
    have hα_nn : ∀ lam', 0 ≤ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam' :=
      fun lam' ↦ cmokgAt_nonneg (f := f) hμ₀ hK₀ σ c hc lamSeq εSeq xRule mRule n ω x m lam'
    have hlower_S : ∀ lam' ∈ S,
        δ / 2 ≤ cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam' := by
      intro lam' hlam'
      have hdist_r : ‖lam - lam'‖ < r := by
        have hmem : lam' ∈ Metric.ball lam r := hlam'.1
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hmem
        exact hmem
      have hdiv_le : 2 / c m ≤ 2 / cMin :=
        div_le_div_of_nonneg_left (by norm_num) hcMin_pos (hcMin_le m)
      have hlip_bound :
          (2 / c m) * ‖lam - lam'‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω ≤ (2 / cMin) * r * B := by
        calc (2 / c m) * ‖lam - lam'‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω
            ≤ (2 / cMin) * ‖lam - lam'‖ * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)) (hω_nn n)
          _ ≤ (2 / cMin) * r * P[fun ω' ↦ ‖f ω'‖ | ℱ n] ω :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdist_r.le (by positivity)) (hω_nn n)
          _ ≤ (2 / cMin) * r * B :=
              mul_le_mul_of_nonneg_left (hB_le n) (by positivity)
      have habs := hω_lip n x m lam lam'
      linarith [(abs_le.mp habs).2]
    have hle_exp : (ρ S).toReal * (δ / 2) ≤
        cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m := by
      have hexp_eq : cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m =
          ∫ lam', cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam' ∂ρ := by
        rw [cmokgExpAt_def, cmokgExpOf_def]
        simp_rw [cmokgAt_def]
      rw [hexp_eq]
      calc (ρ S).toReal * (δ / 2)
          = ∫ _ in S, (δ / 2) ∂ρ := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul]
        _ ≤ ∫ lam' in S, cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam' ∂ρ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ρ S))
              hα_int.integrableOn
              (Metric.isOpen_ball.measurableSet.inter
                Optimization.isClosed_stdSimplex.measurableSet)
              hlower_S
        _ ≤ ∫ lam', cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam' ∂ρ :=
            setIntegral_le_integral hα_int (ae_of_all _ hα_nn)
    have hle_sup : cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m ≤
        supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω := by
      rw [supCmokgExpAt_def]
      exact le_ciSup (hω_bdd n) (x, m)
    linarith
  have hsup_le : supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam ≤ δ := by
    rw [supCmokgAt_def]
    exact ciSup_le fun p ↦ (hpoint_lt p).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact hsup_le.trans_lt (half_lt_self hε)

end ExpectationConvergence

end Papers.arxiv_2302_01310
