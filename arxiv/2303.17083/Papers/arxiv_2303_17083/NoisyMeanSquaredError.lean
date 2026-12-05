module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tadashi Wadayama and Ayano Nakai-Kasai, "Stochastic
Dynamics of Noisy Average Consensus: Analysis and Optimization",
arXiv:2303.17083 (2023-03-29), https://arxiv.org/abs/2303.17083.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_17083/README.md. -/

public import Papers.arxiv_2303_17083.NoisyConsensus

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Continuous-Time Noisy Consensus Moments, MSE Formula, and Asymptotic MSE

This module formalizes Sections 3.1, 4.4, and 4.5 of Tadashi Wadayama and Ayano Nakai-Kasai,
*Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization* (`arXiv:2303.17083v1`):

1. **Continuous-time noisy average consensus SDE solution (`noisyConsensusSol`)**:
   strong Duhamel/Itô representation
   $\bm{x}(t) = \exp(-t\bm{L})\bm{c} + \alpha\int_0^t \exp(-(t-s)\bm{L})\,d\bm{b}(s)$
   driven by the $n$-dimensional standard Wiener process `ProbabilityTheory.multiWienerCoord` on
   `ProbabilityTheory.MultiWienerSpace (Fin n)`, together with the residual error
   $\bm{e}(t) = \bm{x}(t) - \gamma\mathbf{1}$ (`noisyConsensusResidual`).
2. **Continuous-time mean and covariance (`integral_noisyConsensusResidual_apply`,
   `covariance_noisyConsensusResidual_apply`) and Theorem 1
   (`noisyConsensus_mean_and_cov_eq_em_limit`)**:
   for every $t > 0$,
   $\bm{\mu}(t) = \mathbb{E}[\bm{e}(t)] = \exp(-t\bm{L})(\bm{c} - \gamma\mathbf{1}) =
   \lim_{N \to \infty}\bm{\mu}^{(N)}$ and
   $\bm{\Sigma}(t) = \mathrm{Cov}(\bm{e}(t)) =
   \bm{U}\mathrm{diag}(\alpha^2 t, \theta_2, \dots, \theta_n)\bm{U}^\top =
   \lim_{N \to \infty}\bm{\Sigma}^{(N)}$.
3. **Closed-form MSE formula (Corollary 1, `noisyConsensusMSE`,
   `integral_norm_sq_noisyConsensusResidual_eq_mse`)**:
   with $\bm{Q}(t) = \exp(-t\bm{L})(\bm{I} - \frac{1}{n}\mathbf{1}\mathbf{1}^\top)$
   (`meanCovFactor`) and $\bm{c} \sim \mathcal{N}(\bm{0}, \bm{I})$ independent of $\bm{b}$,
   $$\mathsf{MSE}(t) = \mathbb{E}[\|\bm{x}(t) - \gamma\mathbf{1}\|_2^2] =
   \alpha^2 t + \frac{\alpha^2}{2}\sum_{i=2}^n \frac{1 - e^{-2\lambda_i t}}{\lambda_i} +
   \mathrm{tr}(\bm{Q}(t)\bm{Q}(t)^\top).$$
4. **Asymptotic MSE (`asymptoticMSE`, `tendsto_noisyConsensusMSE_sub_asymptoticMSE`)**:
   as $t \to \infty$, $\mathsf{MSE}(t) - \mathsf{AMSE}(t) \to 0$ where
   $\mathsf{AMSE}(t) = \alpha^2 t + \frac{\alpha^2}{2}\sum_{i=2}^n \frac{1}{\lambda_i}$.

## Main declarations

- **Continuous-time SDE & residual**: `noisyConsensusKernel`, `noisyConsensusSol`,
  `noisyConsensusResidual`, `noisyConsensusResidual_eq`.
- **Moments & Theorem 1**: `integral_noisyConsensusResidual_apply`,
  `covariance_noisyConsensusResidual_apply`, `noisyConsensus_mean_and_cov_eq_em_limit`.
- **MSE & Corollary 1**: `meanCovFactor`, `meanCovFactor_mulVec`, `noisyConsensusMSE`,
  `integral_norm_sq_noisyConsensusResidual_cond`, `integral_norm_sq_noisyConsensusResidual_eq_mse`.
- **Asymptotic MSE**: `asymptoticMSE`, `tendsto_noisyConsensusMSE_sub_asymptoticMSE`.
- **Non-vacuity witness**: `noisyConsensus_path3_witness`.

## Source correspondence

Corresponds to `arXiv.tex`, `\label{sde}` (Section 3.1),
`\label{cov_theorem}` (Section 4.4), and `\label{MSE_formula}`,
`\label{AMSE}` (Section 4.5).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Matrix ProbabilityTheory Topology

namespace Papers.arxiv_2303_17083

/-! ### 1. Continuous-Time Noisy Consensus SDE Solution and Residual Error -/

section ContinuousSDE

/-- Deterministic matrix-exponential diffusion kernel
$\alpha \bigl(\exp(-(t - s)\bm{L})\bigr)_{ip}$ for the continuous-time noisy consensus SDE
$d\bm{x}(t) = -\bm{L}\bm{x}(t)\,dt + \alpha\,d\bm{b}(t)$. -/
noncomputable def noisyConsensusKernel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (t : ℝ≥0) (i p : Fin n) (s : ℝ≥0)
    (_ : MultiWienerSpace (Fin n)) : ℝ :=
  α * (NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • weightedLaplacian G μ)) i p

/-- Definitional formula for `noisyConsensusKernel`. -/
theorem noisyConsensusKernel_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (t : ℝ≥0) (i p : Fin n) (s : ℝ≥0)
    (ω : MultiWienerSpace (Fin n)) :
    noisyConsensusKernel G μ α t i p s ω =
      α * (NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • weightedLaplacian G μ)) i p :=
  rfl

private lemma continuous_det_kernel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (t : ℝ≥0) (i p : Fin n) :
    Continuous (fun s : ℝ≥0 ↦
      α * (NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • weightedLaplacian G μ)) i p) := by
  open scoped Matrix.Norms.Operator in
  have h1 : Continuous (fun s : ℝ≥0 ↦ -((t : ℝ) - (s : ℝ)) • weightedLaplacian G μ) :=
    ((continuous_const.sub NNReal.continuous_coe).neg).smul continuous_const
  open scoped Matrix.Norms.Operator in
  have h2 : Continuous (fun s : ℝ≥0 ↦
      NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • weightedLaplacian G μ)) :=
    NormedSpace.exp_continuous.comp h1
  open scoped Matrix.Norms.Operator in
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.mk
      { toFun := fun M ↦ M i p
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  open scoped Matrix.Norms.Operator in
  exact continuous_const.mul (ev.continuous.comp h2)

private lemma brownianIntegrable_of_continuous_det {n : ℕ} {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    BrownianIntegrable (multiWienerFiltration (Fin n)) (multiWienerMeasure (Fin n))
      (fun s (_ : MultiWienerSpace (Fin n)) ↦ f s) := by
  have hadapt : StronglyAdapted (multiWienerFiltration (Fin n))
      (fun s (_ : MultiWienerSpace (Fin n)) ↦ f s) := fun _ ↦ stronglyMeasurable_const
  have hpred := hadapt.isStronglyPredictable_of_continuous fun _ ↦ hf
  refine brownianIntegrable_of_local_bound hpred fun T ↦ ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T)
    hf.continuousOn
  exact ⟨M, fun s hs _ ↦ by simpa [Real.norm_eq_abs] using hM s ⟨zero_le, hs⟩⟩

private lemma brownianIntegrable_noisyConsensusKernel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (α : ℝ) (t : ℝ≥0) (i p : Fin n) :
    BrownianIntegrable (multiWienerFiltration (Fin n)) (multiWienerMeasure (Fin n))
      (noisyConsensusKernel G μ α t i p) :=
  brownianIntegrable_of_continuous_det (continuous_det_kernel G μ α t i p)

/-- Strong Duhamel / Itô solution of the noisy average consensus SDE
$d\bm{x}(t) = -\bm{L}\bm{x}(t)\,dt + \alpha\,d\bm{b}(t)$ with initial state $\bm{x}(0) = \bm{c}$:
$$x_i(t) = (\exp(-t\bm{L})\bm{c})_i + \sum_{p=1}^n \int_0^t \alpha
\bigl(\exp(-(t-s)\bm{L})\bigr)_{ip}\,db_p(s).$$ -/
noncomputable def noisyConsensusSol {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) : ℝ :=
  (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ c) i +
    ∑ p : Fin n,
      (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
        (noisyConsensusKernel G μ α t i p) t ω

/-- Definitional formula for `noisyConsensusSol`. -/
theorem noisyConsensusSol_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) :
    noisyConsensusSol G μ α c t ω i =
      (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ c) i +
        ∑ p : Fin n,
          (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
            (noisyConsensusKernel G μ α t i p) t ω :=
  rfl

/-- Continuous-time residual error vector $\bm{e}(t) = \bm{x}(t) - \gamma\mathbf{1}$. -/
noncomputable def noisyConsensusResidual {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) : ℝ :=
  noisyConsensusSol G μ α c t ω i - (consensusAvgVec (WithLp.toLp 2 c)).ofLp i

/-- Explicit decomposition of the continuous-time residual error $\bm{e}(t)$ into its
deterministic transient $\exp(-t\bm{L})(\bm{c} - \gamma\mathbf{1})$ plus the stochastic Itô
convolution $\alpha \int_0^t \exp(-(t-s)\bm{L})\,d\bm{b}(s)$. -/
theorem noisyConsensusResidual_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) :
    noisyConsensusResidual G μ α c t ω i =
      (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
          (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) i +
        ∑ p : Fin n,
          (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
            (noisyConsensusKernel G μ α t i p) t ω := by
  let L := weightedLaplacian G μ
  let gammaVec : Fin n → ℝ := (consensusAvgVec (WithLp.toLp 2 c)).ofLp
  have h1 : NormedSpace.exp (-(t : ℝ) • L) *ᵥ (1 : Fin n → ℝ) = 1 :=
    exp_neg_smul_weightedLaplacian_mulVec_one G μ (t : ℝ)
  have hgamma : NormedSpace.exp (-(t : ℝ) • L) *ᵥ gammaVec = gammaVec := by
    have hgv : gammaVec = consensusAvg (WithLp.toLp 2 c) • (1 : Fin n → ℝ) := rfl
    rw [hgv, Matrix.mulVec_smul, h1]
  have hsub :
      (NormedSpace.exp (-(t : ℝ) • L) *ᵥ c) i - gammaVec i =
        (NormedSpace.exp (-(t : ℝ) • L) *ᵥ (c - gammaVec)) i := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hgamma]
  unfold noisyConsensusResidual noisyConsensusSol
  dsimp only [L, gammaVec] at hsub ⊢
  linarith

end ContinuousSDE

/-! ### 2. Orthogonality of Independent Coordinate Itô Integrals and Exact Moments -/

section ContinuousMoments

private noncomputable def unifGrid (t : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  t * ((j : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0))

private lemma unifGrid_succ_top (t : ℝ≥0) (m : ℕ) : unifGrid t m (m + 1) = t := by
  simp [unifGrid]

private lemma monotone_unifGrid (t : ℝ≥0) (m : ℕ) : Monotone (unifGrid t m) := by
  intro i j hij
  dsimp [unifGrid]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

private lemma unifGrid_sub_le (t : ℝ≥0) (m j : ℕ) :
    (unifGrid t m (j + 1) : ℝ) - (unifGrid t m j : ℝ) ≤ (t : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  push_cast [unifGrid]
  have hle : (t : ℝ) * (((j : ℝ) + 1) / ((m : ℝ) + 1)) - (t : ℝ) * ((j : ℝ) / ((m : ℝ) + 1)) =
      (t : ℝ) / ((m : ℝ) + 1) := by ring
  linarith

private lemma tendsto_eLpNorm_simpleHolding_unifGrid {n : ℕ} {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) :
    Tendsto
      (fun m : ℕ ↦ eLpNorm
        (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
          simpleHolding (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j)) p.1 p.2 - f p.1)
        2 ((timeMeasure t).prod (multiWienerMeasure (Fin n))))
      atTop (𝓝 0) := by
  let P := multiWienerMeasure (Fin n)
  let μ := (timeMeasure t).prod P
  have hnull : μ ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set (MultiWienerSpace (Fin n)))) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases ht0 : t = 0
  · subst ht0
    filter_upwards with m
    have hμ0 : μ = 0 := by simp [μ, timeMeasure_zero]
    change eLpNorm _ 2 μ ≤ ε
    rw [hμ0, eLpNorm_measure_zero]
    exact zero_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have htsq_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have huc : UniformContinuousOn f (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  let ε' : ℝ := if ε = ⊤ then 1 else ε.toReal
  have hε'_pos : 0 < ε' := by
    dsimp only [ε']; split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hε.ne' htop
  have hε'_le : ENNReal.ofReal ε' ≤ ε := by
    dsimp only [ε']; split_ifs with htop
    · subst htop; exact le_top
    · exact ENNReal.ofReal_toReal_le
  have hc_pos : 0 < min 1 (ε' / (2 * Real.sqrt (t : ℝ))) :=
    lt_min zero_lt_one (div_pos hε'_pos (by positivity))
  obtain ⟨δ_real, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc
    (min 1 (ε' / (2 * Real.sqrt (t : ℝ)))) hc_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t : ℝ) / δ_real)
  filter_upwards [eventually_ge_atTop M₀] with m hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hstep_lt : (t : ℝ) / ((m + 1 : ℕ) : ℝ) < δ_real := by
    rw [div_lt_iff₀ hm1_pos]
    have hlt1 : (t : ℝ) < (M₀ : ℝ) * δ_real := (div_lt_iff₀ hδ_pos).mp hM₀
    have hle2 : (M₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (hm.trans (Nat.le_succ m))
    nlinarith
  let c : ℝ := min 1 (ε' / (2 * Real.sqrt (t : ℝ)))
  have hc_nonneg : 0 ≤ c := hc_pos.le
  have hsm_sh : IsStronglyPredictable (multiWienerFiltration (Fin n))
      (simpleHolding (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j))) :=
    isStronglyPredictable_simpleHolding fun _ _ ↦ stronglyMeasurable_const
  have hadapt_f : StronglyAdapted (multiWienerFiltration (Fin n))
      (fun s (_ : MultiWienerSpace (Fin n)) ↦ f s) := fun _ ↦ stronglyMeasurable_const
  have hsm_f := hadapt_f.isStronglyPredictable_of_continuous fun _ ↦ hf
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
        simpleHolding (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j)) p.1 p.2 - f p.1) μ :=
    ((hsm_sh.mono (multiWienerFiltration (Fin n)).predictable_le_prod).sub
      (hsm_f.mono (multiWienerFiltration (Fin n)).predictable_le_prod)).aestronglyMeasurable
  have hbound_ae : ∀ᵐ p ∂μ,
      ‖simpleHolding (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j)) p.1 p.2 - f p.1‖ ≤
        c := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hp
    have hu : u ∈ Set.Ioc 0 t := by simpa using hp
    have hex : ∃ j < m + 1, u ∈ Set.Ioc (unifGrid t m j) (unifGrid t m (j + 1)) := by
      have hu_le : (u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ ht_pos]
        exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hu.2) hm1_pos.le).trans_eq
          (mul_comm _ _)
      let j := Nat.ceil ((u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ)) - 1
      have hj_lt : j < m + 1 := by
        have hceil : Nat.ceil ((u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ)) ≤ m + 1 :=
          Nat.ceil_le.mpr hu_le
        dsimp [j]; omega
      have hceil_pos : 1 ≤ Nat.ceil ((u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ)) :=
        Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr
          (div_pos (mul_pos (NNReal.coe_pos.mpr hu.1) hm1_pos) ht_pos))
      have hj_lt_ceil : j < Nat.ceil ((u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ)) := by
        dsimp [j]; omega
      have hceil_le_j1 : Nat.ceil ((u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ)) ≤ j + 1 := by
        dsimp [j]; omega
      have hj_le : (j : ℝ) < (u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ) :=
        Nat.lt_ceil.mp hj_lt_ceil
      have hj1_ge : (u : ℝ) * ((m + 1 : ℕ) : ℝ) / (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) :=
        Nat.ceil_le.mp hceil_le_j1
      refine ⟨j, hj_lt, ?_, ?_⟩
      · rw [← NNReal.coe_lt_coe]
        simp only [unifGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        have h2 := (lt_div_iff₀ ht_pos).mp hj_le
        rw [mul_div_assoc', div_lt_iff₀ hm1_pos]
        linarith
      · rw [← NNReal.coe_le_coe]
        simp only [unifGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
        have h2 := (div_le_iff₀ ht_pos).mp hj1_ge
        rw [mul_div_assoc', le_div_iff₀ hm1_pos]
        linarith
    obtain ⟨j, hj_lt, hu_mem⟩ := hex
    rw [simpleHolding_of_mem_Ioc (fun _ _ _ _ hij ↦ monotone_unifGrid t m hij) hj_lt hu_mem,
      Real.norm_eq_abs]
    have hgrid_mem : unifGrid t m j ∈ Set.Icc (0 : ℝ≥0) t :=
      ⟨zero_le, (monotone_unifGrid t m hj_lt.le).trans_eq (unifGrid_succ_top t m)⟩
    have hu_Icc : u ∈ Set.Icc (0 : ℝ≥0) t := ⟨zero_le, hu.2⟩
    have hdist : dist (unifGrid t m j) u < δ_real := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hu_mem.1.le)),
        neg_sub]
      have hle1 : (u : ℝ) - (unifGrid t m j : ℝ) ≤
          (unifGrid t m (j + 1) : ℝ) - (unifGrid t m j : ℝ) :=
        sub_le_sub_right (NNReal.coe_le_coe.mpr hu_mem.2) _
      exact (hle1.trans (unifGrid_sub_le t m j)).trans_lt hstep_lt
    exact (hδ (unifGrid t m j) hgrid_mem u hu_Icc hdist).le
  have hnorm_le : eLpNorm
      (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
        simpleHolding (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j)) p.1 p.2 - f p.1)
      2 μ ≤ ENNReal.ofReal c * (μ Set.univ) ^ (1 / (2 : ℝ)) := by
    have := eLpNorm_le_of_ae_bound (p := 2) hmeas hbound_ae
    simpa [hc_nonneg, mul_comm] using this
  have hμ_univ : μ Set.univ = ENNReal.ofReal (t : ℝ) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
      ENNReal.ofReal_coe_nnreal]
  have hrpow : ENNReal.ofReal (t : ℝ) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt (t : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos ht_pos]
  rw [hμ_univ, hrpow, ← ENNReal.ofReal_mul hc_nonneg] at hnorm_le
  refine hnorm_le.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hε'_le)
  calc c * Real.sqrt (t : ℝ)
      ≤ (ε' / (2 * Real.sqrt (t : ℝ))) * Real.sqrt (t : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) htsq_pos.le
    _ = ε' / 2 := by field_simp [htsq_pos.ne']
    _ ≤ ε' := half_le_self hε'_pos.le

private lemma brownianIntegrable_det_simpleHolding {n : ℕ} (t : ℝ≥0) (m : ℕ) (f : ℝ≥0 → ℝ) :
    BrownianIntegrable (multiWienerFiltration (Fin n)) (multiWienerMeasure (Fin n))
      (simpleHolding (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j))) := by
  refine brownianIntegrable_of_bound
    (isStronglyPredictable_simpleHolding fun _ _ ↦ stronglyMeasurable_const)
    (K := ∑ j ∈ Finset.range (m + 1), |f (unifGrid t m j)|) fun u _ ↦ ?_
  simp only [simpleHolding_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hu : u ∈ Set.Ioc (unifGrid t m j) (unifGrid t m (j + 1)) <;> simp [hu]

private lemma integral_mul_itoIntegral_ne {n : ℕ} {f g : ℝ≥0 → ℝ} (hf : Continuous f)
    (hg : Continuous g) {p q : Fin n} (hpq : p ≠ q) (t : ℝ≥0) :
    ∫ ω : MultiWienerSpace (Fin n),
        (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
          (fun s _ ↦ f s) t ω *
        (isFilteredPreBrownianReal_multiWienerCoord q).itoIntegral
          (fun s _ ↦ g s) t ω
      ∂(multiWienerMeasure (Fin n)) = 0 := by
  let P := multiWienerMeasure (Fin n)
  let hWp := isFilteredPreBrownianReal_multiWienerCoord p
  let hWq := isFilteredPreBrownianReal_multiWienerCoord q
  have hcp : ∀ᵐ ω ∂P, Continuous (fun s ↦ multiWienerCoord p s ω) :=
    ae_of_all _ (continuous_multiWienerCoord p)
  have hcq : ∀ᵐ ω ∂P, Continuous (fun s ↦ multiWienerCoord q s ω) :=
    ae_of_all _ (continuous_multiWienerCoord q)
  have hHf : BrownianIntegrable (multiWienerFiltration (Fin n)) P (fun s _ ↦ f s) :=
    brownianIntegrable_of_continuous_det hf
  have hHg : BrownianIntegrable (multiWienerFiltration (Fin n)) P (fun s _ ↦ g s) :=
    brownianIntegrable_of_continuous_det hg
  let If : MultiWienerSpace (Fin n) → ℝ := hWp.itoIntegral (fun s _ ↦ f s) t
  let Ig : MultiWienerSpace (Fin n) → ℝ := hWq.itoIntegral (fun s _ ↦ g s) t
  let Sf (m : ℕ) : MultiWienerSpace (Fin n) → ℝ :=
    simpleGains (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j)) (multiWienerCoord p) t
  let Sg (m : ℕ) : MultiWienerSpace (Fin n) → ℝ :=
    simpleGains (unifGrid t m) (m + 1) (fun j _ ↦ g (unifGrid t m j)) (multiWienerCoord q) t
  have hSf_indist (m : ℕ) :
      hWp.itoIntegral (simpleHolding (unifGrid t m) (m + 1)
        (fun j _ ↦ f (unifGrid t m j))) ≡ᵐ[P]
        simpleGains (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j))
          (multiWienerCoord p) :=
    hWp.itoIntegral_simpleHolding_indist hcp ((monotone_unifGrid t m).monotoneOn _)
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const _)
  have hSg_indist (m : ℕ) :
      hWq.itoIntegral (simpleHolding (unifGrid t m) (m + 1)
        (fun j _ ↦ g (unifGrid t m j))) ≡ᵐ[P]
        simpleGains (unifGrid t m) (m + 1) (fun j _ ↦ g (unifGrid t m j))
          (multiWienerCoord q) :=
    hWq.itoIntegral_simpleHolding_indist hcq ((monotone_unifGrid t m).monotoneOn _)
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const _)
  have hSf_mem (m : ℕ) : MemLp (Sf m) 2 P :=
    (hWp.memLp_itoIntegral hcp (brownianIntegrable_det_simpleHolding t m f) t).ae_eq
      ((hSf_indist m).ae_eq_eval t)
  have hSg_mem (m : ℕ) : MemLp (Sg m) 2 P :=
    (hWq.memLp_itoIntegral hcq (brownianIntegrable_det_simpleHolding t m g) t).ae_eq
      ((hSg_indist m).ae_eq_eval t)
  have hIf_mem : MemLp If 2 P := hWp.memLp_itoIntegral hcp hHf t
  have hIg_mem : MemLp Ig 2 P := hWq.memLp_itoIntegral hcq hHg t
  have hSf_tendsto : Tendsto (fun m : ℕ ↦ eLpNorm (Sf m - If) 2 P) atTop (𝓝 0) :=
    (hWp.isBrownianItoIntegral_itoIntegral hcp hHf).tendsto_simpleGains t
      (fun k ↦ k + 1) (unifGrid t) (fun m j _ ↦ f (unifGrid t m j))
      (fun m ↦ (monotone_unifGrid t m).monotoneOn _)
      (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ memLp_const _)
      (tendsto_eLpNorm_simpleHolding_unifGrid hf t)
  have hSg_tendsto : Tendsto (fun m : ℕ ↦ eLpNorm (Sg m - Ig) 2 P) atTop (𝓝 0) :=
    (hWq.isBrownianItoIntegral_itoIntegral hcq hHg).tendsto_simpleGains t
      (fun k ↦ k + 1) (unifGrid t) (fun m j _ ↦ g (unifGrid t m j))
      (fun m ↦ (monotone_unifGrid t m).monotoneOn _)
      (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ memLp_const _)
      (tendsto_eLpNorm_simpleHolding_unifGrid hg t)
  have hSfSg_zero (m : ℕ) : ∫ ω, Sf m ω * Sg m ω ∂P = 0 := by
    let F_single : SingleWienerSpace → ℝ :=
      simpleGains (unifGrid t m) (m + 1) (fun j _ ↦ f (unifGrid t m j)) gluedWienerProcess t
    let G_single : SingleWienerSpace → ℝ :=
      simpleGains (unifGrid t m) (m + 1) (fun j _ ↦ g (unifGrid t m j)) gluedWienerProcess t
    have hF_meas : Measurable F_single := by
      have hF_eq : F_single = fun ω ↦ ∑ j ∈ Finset.range (m + 1),
          f (unifGrid t m j) *
            (gluedWienerProcess (min (unifGrid t m (j + 1)) t) ω -
              gluedWienerProcess (min (unifGrid t m j) t) ω) := by
        ext ω; simp [F_single, simpleGains_def]
      rw [hF_eq]
      refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
      exact (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)
    have hG_meas : Measurable G_single := by
      have hG_eq : G_single = fun ω ↦ ∑ j ∈ Finset.range (m + 1),
          g (unifGrid t m j) *
            (gluedWienerProcess (min (unifGrid t m (j + 1)) t) ω -
              gluedWienerProcess (min (unifGrid t m j) t) ω) := by
        ext ω; simp [G_single, simpleGains_def]
      rw [hG_eq]
      refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
      exact (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)
    let H_coord (k : Fin n) : SingleWienerSpace → ℝ :=
      if k = p then F_single else if k = q then G_single else fun _ ↦ 0
    have hH_meas (k : Fin n) : AEMeasurable (H_coord k) stdWienerInfinitePi := by
      dsimp only [H_coord]; split_ifs
      · exact hF_meas.aemeasurable
      · exact hG_meas.aemeasurable
      · exact aemeasurable_const
    have hind : IndepFun (Sf m) (Sg m) P := by
      have hi := (iIndepFun_pi (μ := fun _ : Fin n ↦ stdWienerInfinitePi) hH_meas).indepFun hpq
      have hkp : (fun ω : MultiWienerSpace (Fin n) ↦ H_coord p (ω p)) = Sf m := by
        ext ω; simp [H_coord, F_single, Sf, simpleGains_def, multiWienerCoord_apply]
      have hkq : (fun ω : MultiWienerSpace (Fin n) ↦ H_coord q (ω q)) = Sg m := by
        ext ω; simp [H_coord, hpq.symm, G_single, Sg, simpleGains_def, multiWienerCoord_apply]
      simpa [P, multiWienerMeasure_def, hkp, hkq] using hi
    have hprod := hind.integral_mul_eq_mul_integral
      ((hSf_mem m).integrable one_le_two).aestronglyMeasurable
      ((hSg_mem m).integrable one_le_two).aestronglyMeasurable
    simp only [Pi.mul_apply] at hprod
    have hSf_int : ∫ ω, Sf m ω ∂P = 0 := by
      rw [← integral_congr_ae ((hSf_indist m).ae_eq_eval t)]
      exact hWp.integral_itoIntegral_eq_zero hcp (brownianIntegrable_det_simpleHolding t m f) t
    rw [hprod, hSf_int, zero_mul]
  have hnorm_lim : Tendsto (fun m : ℕ ↦ (eLpNorm (Sf m) 2 P).toReal) atTop
      (𝓝 (eLpNorm If 2 P).toReal) := by
    have hdiff : Tendsto (fun m : ℕ ↦ (eLpNorm (Sf m - If) 2 P).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hSf_tendsto
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdiff
    rw [Real.norm_eq_abs]
    have h1 : eLpNorm (Sf m) 2 P ≤ eLpNorm (Sf m - If) 2 P + eLpNorm If 2 P := by
      simpa [sub_add_cancel] using eLpNorm_add_le (f := Sf m - If) (g := If) one_le_two
    have h2 : eLpNorm If 2 P ≤ eLpNorm (Sf m - If) 2 P + eLpNorm (Sf m) 2 P := by
      have hsub : If = -(Sf m - If) + Sf m := by ext ω; simp
      calc eLpNorm If 2 P
          = eLpNorm (-(Sf m - If) + Sf m) 2 P := by rw [← hsub]
        _ ≤ eLpNorm (-(Sf m - If)) 2 P + eLpNorm (Sf m) 2 P :=
            eLpNorm_add_le (f := -(Sf m - If)) (g := Sf m) one_le_two
        _ = eLpNorm (Sf m - If) 2 P + eLpNorm (Sf m) 2 P := by rw [eLpNorm_neg]
    have ht1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨((hSf_mem m).sub hIf_mem).eLpNorm_ne_top, hIf_mem.eLpNorm_ne_top⟩) h1
    have ht2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨((hSf_mem m).sub hIf_mem).eLpNorm_ne_top, (hSf_mem m).eLpNorm_ne_top⟩) h2
    rw [ENNReal.toReal_add ((hSf_mem m).sub hIf_mem).eLpNorm_ne_top hIf_mem.eLpNorm_ne_top] at ht1
    rw [ENNReal.toReal_add ((hSf_mem m).sub hIf_mem).eLpNorm_ne_top
      (hSf_mem m).eLpNorm_ne_top] at ht2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨B, hB⟩ := hnorm_lim.isBoundedUnder_le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hB
  have hsq_eq (u : MultiWienerSpace (Fin n) → ℝ) (hu : MemLp u 2 P) :
      ∫ ω, u ω ^ 2 ∂P = (eLpNorm u 2 P).toReal ^ 2 := by
    have hnonneg : 0 ≤ ∫ ω, u ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hlint : ∫⁻ ω, ‖u ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, u ω ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hu.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg (u ω)) 2,
        sq_abs]
    have hnorm : eLpNorm u 2 P = (ENNReal.ofReal (∫ ω, u ω ^ 2 ∂P)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hu.aestronglyMeasurable, ENNReal.toReal_ofNat]
      simp_rw [hlint]
    rw [hnorm, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnonneg,
      ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  have hcs (u v : MultiWienerSpace (Fin n) → ℝ) (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
      ‖∫ ω, u ω * v ω ∂P‖ ≤ (eLpNorm u 2 P).toReal * (eLpNorm v 2 P).toReal := by
    let a := (eLpNorm u 2 P).toReal
    let b := (eLpNorm v 2 P).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    have h_amgm (r : ℝ) (hr : 0 < r) :
        ‖∫ ω, u ω * v ω ∂P‖ ≤ (r * a ^ 2 + r⁻¹ * b ^ 2) / 2 := by
      have hpt (ω : MultiWienerSpace (Fin n)) :
          ‖u ω * v ω‖ ≤ (r * u ω ^ 2 + r⁻¹ * v ω ^ 2) / 2 := by
        rw [Real.norm_eq_abs, abs_le]
        have h1 : 0 ≤ (Real.sqrt r * u ω - (Real.sqrt r)⁻¹ * v ω) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (Real.sqrt r * u ω + (Real.sqrt r)⁻¹ * v ω) ^ 2 := sq_nonneg _
        have hsq1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
        have hsq2 : (Real.sqrt r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, hsq1]
        have h1' : 0 ≤ r * u ω ^ 2 - 2 * (u ω * v ω) + r⁻¹ * v ω ^ 2 := by
          convert h1 using 1
          ring_nf
          rw [hsq1, hsq2, mul_assoc (u ω * v ω), mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hr),
            mul_one]
          ring
        have h2' : 0 ≤ r * u ω ^ 2 + 2 * (u ω * v ω) + r⁻¹ * v ω ^ 2 := by
          convert h2 using 1
          ring_nf
          rw [hsq1, hsq2, mul_assoc (u ω * v ω), mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hr),
            mul_one]
          ring
        constructor <;> linarith
      calc ‖∫ ω, u ω * v ω ∂P‖
          ≤ ∫ ω, ‖u ω * v ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (r * u ω ^ 2 + r⁻¹ * v ω ^ 2) / 2 ∂P :=
            integral_mono (hu.integrable_mul hv).norm
              (((hu.integrable_sq.const_mul r).add (hv.integrable_sq.const_mul r⁻¹)).div_const 2)
              hpt
        _ = (r * a ^ 2 + r⁻¹ * b ^ 2) / 2 := by
            rw [integral_div, integral_add (hu.integrable_sq.const_mul r)
              (hv.integrable_sq.const_mul r⁻¹), integral_const_mul, integral_const_mul,
              hsq_eq u hu, hsq_eq v hv]
    by_cases ha0 : a = 0
    · have h0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) * a ^ 2 + (k + 1 : ℝ)⁻¹ * b ^ 2) / 2)
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [ha0] using (hinv.mul_const (b ^ 2)).div_const 2
      have hle0 : ‖∫ ω, u ω * v ω ∂P‖ ≤ 0 :=
        ge_of_tendsto h0 (eventually_atTop.mpr ⟨0, fun k _ ↦ h_amgm (k + 1) (by positivity)⟩)
      rw [Real.norm_eq_abs] at hle0
      exact le_trans hle0 (mul_nonneg ha hb)
    · by_cases hb0 : b = 0
      · have h0 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹) * a ^ 2 + (k + 1 : ℝ) * b ^ 2) / 2)
            atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [hb0] using (hinv.mul_const (a ^ 2)).div_const 2
        have hle0 : ‖∫ ω, u ω * v ω ∂P‖ ≤ 0 :=
          ge_of_tendsto h0
            (eventually_atTop.mpr ⟨0, fun k _ ↦ by
              simpa using h_amgm ((k + 1 : ℝ)⁻¹) (by positivity)⟩)
        rw [Real.norm_eq_abs] at hle0
        exact le_trans hle0 (mul_nonneg ha hb)
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        calc ‖∫ ω, u ω * v ω ∂P‖
            ≤ ((b / a) * a ^ 2 + (b / a)⁻¹ * b ^ 2) / 2 := h_amgm (b / a) (div_pos hbpos hapos)
          _ = a * b := by field_simp [hapos.ne', hbpos.ne']; ring
  have hlim_prod : Tendsto (fun m : ℕ ↦ ∫ ω, Sf m ω * Sg m ω ∂P) atTop
      (𝓝 (∫ ω, If ω * Ig ω ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_zero : Tendsto (fun m : ℕ ↦
        max 0 B * (eLpNorm (Sg m - Ig) 2 P).toReal +
          (eLpNorm (Sf m - If) 2 P).toReal * (eLpNorm Ig 2 P).toReal) atTop (𝓝 0) := by
      have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hSg_tendsto).const_mul (max 0 B)
      have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hSf_tendsto).mul_const
        (eLpNorm Ig 2 P).toReal
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
    filter_upwards [eventually_ge_atTop M₀] with m hm
    have hint1 : Integrable (fun ω ↦ Sf m ω * Sg m ω) P :=
      (hSf_mem m).integrable_mul (hSg_mem m)
    have hint2 : Integrable (fun ω ↦ If ω * Ig ω) P :=
      hIf_mem.integrable_mul hIg_mem
    have hint3 : Integrable (fun ω ↦ Sf m ω * (Sg m ω - Ig ω)) P :=
      (hSf_mem m).integrable_mul ((hSg_mem m).sub hIg_mem)
    have hint4 : Integrable (fun ω ↦ (Sf m ω - If ω) * Ig ω) P :=
      ((hSf_mem m).sub hIf_mem).integrable_mul hIg_mem
    have hsplit :
        (∫ ω, Sf m ω * Sg m ω ∂P) - (∫ ω, If ω * Ig ω ∂P) =
          (∫ ω, Sf m ω * (Sg m ω - Ig ω) ∂P) + (∫ ω, (Sf m ω - If ω) * Ig ω ∂P) := by
      have hpt : (fun ω ↦ Sf m ω * Sg m ω - If ω * Ig ω) =
          fun ω ↦ Sf m ω * (Sg m ω - Ig ω) + (Sf m ω - If ω) * Ig ω := by ext ω; ring
      rw [← integral_sub hint1 hint2, hpt, integral_add hint3 hint4]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hcs1 := hcs (Sf m) (Sg m - Ig) (hSf_mem m) ((hSg_mem m).sub hIg_mem)
    have hcs2 := hcs (Sf m - If) Ig ((hSf_mem m).sub hIf_mem) hIg_mem
    have hSfm_le : (eLpNorm (Sf m) 2 P).toReal ≤ max 0 B :=
      (hM₀ m hm).trans (le_max_right 0 B)
    have h1 := mul_le_mul_of_nonneg_right hSfm_le
      (ENNReal.toReal_nonneg (a := eLpNorm (Sg m - Ig) 2 P))
    dsimp only [Pi.sub_apply] at hcs1 hcs2
    linarith
  have hlim_zero : Tendsto (fun m : ℕ ↦ ∫ ω, Sf m ω * Sg m ω ∂P) atTop (𝓝 0) := by
    simp_rw [hSfSg_zero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_prod hlim_zero

/-- Exact entrywise expectation of the continuous-time residual error $\bm{e}(t)$ under
`multiWienerMeasure (Fin n)`:
$\mathbb{E}[e_i(t)] = (\exp(-t\bm{L})(\bm{c} - \gamma\mathbf{1}))_i$. -/
theorem integral_noisyConsensusResidual_apply {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (α : ℝ) (c : Fin n → ℝ) (t : ℝ≥0)
    (i : Fin n) :
    ∫ ω : MultiWienerSpace (Fin n),
        noisyConsensusResidual G μ α c t ω i
      ∂(multiWienerMeasure (Fin n)) =
      (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
        (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) i := by
  let P := multiWienerMeasure (Fin n)
  let m₀ := (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
    (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) i
  have hfun :
      (fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i) =
      fun ω ↦ m₀ + ∑ p : Fin n,
        (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
          (noisyConsensusKernel G μ α t i p) t ω :=
    funext fun ω ↦ noisyConsensusResidual_eq G μ α c t ω i
  have hint_term (p : Fin n) : Integrable
      (fun ω : MultiWienerSpace (Fin n) ↦
        (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
          (noisyConsensusKernel G μ α t i p) t ω) P :=
    ((isFilteredPreBrownianReal_multiWienerCoord p).memLp_itoIntegral
      (ae_of_all _ (continuous_multiWienerCoord p))
      (brownianIntegrable_noisyConsensusKernel G μ α t i p) t).integrable one_le_two
  have hint_sum : Integrable
      (fun ω : MultiWienerSpace (Fin n) ↦
        ∑ p : Fin n,
          (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
            (noisyConsensusKernel G μ α t i p) t ω) P :=
    integrable_finsetSum Finset.univ fun p _ ↦ hint_term p
  rw [hfun, integral_add (integrable_const m₀) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun p _ ↦ hint_term p]
  have hzero :
      (∑ p : Fin n, ∫ ω : MultiWienerSpace (Fin n),
        (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
          (noisyConsensusKernel G μ α t i p) t ω ∂P) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    exact (isFilteredPreBrownianReal_multiWienerCoord p).integral_itoIntegral_eq_zero
      (ae_of_all _ (continuous_multiWienerCoord p))
      (brownianIntegrable_noisyConsensusKernel G μ α t i p) t
  rw [hzero, add_zero]

private lemma intervalIntegral_exp_two_mul_sub {lam T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * (T - s)) =
      (1 - Real.exp (-2 * lam * T)) / (2 * lam) := by
  have h2lam : 2 * lam ≠ 0 := by positivity
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * lam * (T - u)) / (2 * lam))
        (Real.exp (-2 * lam * (T - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -2 * lam * (T - u)) (2 * lam) s := by
      simpa using ((hasDerivAt_id s).const_sub T).const_mul (-2 * lam)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * lam * (T - u)))
        (Real.exp (-2 * lam * (T - s)) * (2 * lam)) s :=
      (Real.hasDerivAt_exp _).comp s h1
    simpa [mul_div_cancel_right₀ _ h2lam] using h2.div_const (2 * lam)
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-2 * lam * (T - s))) volume 0 T :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-2 * lam * (T - s))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

/-- Exact entrywise covariance of the continuous-time residual error $\bm{e}(t)$ under
`multiWienerMeasure (Fin n)` for $t > 0$:
$\mathrm{Cov}(e_i(t), e_j(t)) = (\bm{U}\,\mathrm{diag}(\alpha^2 t, \theta_2, \dots, \theta_n)\,
\bm{U}^\top)_{ij}$. -/
theorem covariance_noisyConsensusResidual_apply {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (α : ℝ) (c : Fin n → ℝ) {t : ℝ≥0} (_ht : 0 < (t : ℝ)) (i j : Fin n) :
    cov[fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i,
        fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω j;
        multiWienerMeasure (Fin n)] =
      (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ) i j := by
  let P := multiWienerMeasure (Fin n)
  let L := weightedLaplacian G μ
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  let I_term (idx p : Fin n) (ω : MultiWienerSpace (Fin n)) : ℝ :=
    (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
      (noisyConsensusKernel G μ α t idx p) t ω
  let Z (idx : Fin n) (ω : MultiWienerSpace (Fin n)) : ℝ := ∑ p : Fin n, I_term idx p ω
  have hI_mem (idx p : Fin n) : MemLp (I_term idx p) 2 P :=
    (isFilteredPreBrownianReal_multiWienerCoord p).memLp_itoIntegral
      (ae_of_all _ (continuous_multiWienerCoord p))
      (brownianIntegrable_noisyConsensusKernel G μ α t idx p) t
  have hZ_mem (idx : Fin n) : MemLp (Z idx) 2 P :=
    memLp_finsetSum Finset.univ fun p _ ↦ hI_mem idx p
  have hZ_int (idx : Fin n) : ∫ ω, Z idx ω ∂P = 0 := by
    dsimp only [Z]
    rw [integral_finsetSum Finset.univ fun p _ ↦ (hI_mem idx p).integrable one_le_two]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    exact (isFilteredPreBrownianReal_multiWienerCoord p).integral_itoIntegral_eq_zero
      (ae_of_all _ (continuous_multiWienerCoord p))
      (brownianIntegrable_noisyConsensusKernel G μ α t idx p) t
  let m₀ (idx : Fin n) : ℝ :=
    (NormedSpace.exp (-(t : ℝ) • L) *ᵥ (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) idx
  have hX_eq (idx : Fin n) :
      (fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω idx) =
      fun ω ↦ m₀ idx + Z idx ω :=
    funext fun ω ↦ noisyConsensusResidual_eq G μ α c t ω idx
  have hX_mem (idx : Fin n) :
      MemLp (fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω idx) 2 P := by
    rw [hX_eq]; exact (memLp_const _).add (hZ_mem idx)
  rw [ProbabilityTheory.covariance_eq_sub (hX_mem i) (hX_mem j)]
  have hprod_fn :
      (fun ω : MultiWienerSpace (Fin n) ↦
        noisyConsensusResidual G μ α c t ω i * noisyConsensusResidual G μ α c t ω j) =
      fun ω ↦ (m₀ i + Z i ω) * (m₀ j + Z j ω) := by
    ext ω; exact congrArg₂ (· * ·) (congrFun (hX_eq i) ω) (congrFun (hX_eq j) ω)
  change ∫ ω, (noisyConsensusResidual G μ α c t ω i * noisyConsensusResidual G μ α c t ω j) ∂P -
    (∫ ω, noisyConsensusResidual G μ α c t ω i ∂P) *
      (∫ ω, noisyConsensusResidual G μ α c t ω j ∂P) = _
  rw [integral_noisyConsensusResidual_apply G μ α c t i,
    integral_noisyConsensusResidual_apply G μ α c t j, hprod_fn]
  have hZ_prod_int : Integrable (fun ω ↦ Z i ω * Z j ω) P :=
    (hZ_mem i).integrable_mul (hZ_mem j)
  have hZ_i_int : Integrable (Z i) P := (hZ_mem i).integrable one_le_two
  have hZ_j_int : Integrable (Z j) P := (hZ_mem j).integrable one_le_two
  have hexpand_int :
      (∫ ω, (m₀ i + Z i ω) * (m₀ j + Z j ω) ∂P) =
      m₀ i * m₀ j + ∫ ω, Z i ω * Z j ω ∂P := by
    have hpt :
        (fun ω : MultiWienerSpace (Fin n) ↦ (m₀ i + Z i ω) * (m₀ j + Z j ω)) =
        fun ω ↦ (m₀ i * m₀ j + m₀ i * Z j ω) + (Z i ω * m₀ j + Z i ω * Z j ω) := by
      ext ω; ring
    have hint1 : Integrable (fun ω : MultiWienerSpace (Fin n) ↦ m₀ i * m₀ j + m₀ i * Z j ω) P :=
      (integrable_const _).add (hZ_j_int.const_mul _)
    have hint2 : Integrable (fun ω : MultiWienerSpace (Fin n) ↦ Z i ω * m₀ j + Z i ω * Z j ω) P :=
      (hZ_i_int.mul_const _).add hZ_prod_int
    rw [hpt, integral_add hint1 hint2,
      integral_add (integrable_const _) (hZ_j_int.const_mul _),
      integral_add (hZ_i_int.mul_const _) hZ_prod_int,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
      hZ_int i, hZ_int j, mul_zero, zero_mul, add_zero, zero_add]
  rw [hexpand_int]
  have hm_eq :
      (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
          (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) i *
        (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
          (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) j = m₀ i * m₀ j := rfl
  rw [hm_eq, add_sub_cancel_left]
  have hZ_prod_expand :
      (∫ ω, Z i ω * Z j ω ∂P) = ∑ p : Fin n, ∫ ω, I_term i p ω * I_term j p ω ∂P := by
    have hpt :
        (fun ω : MultiWienerSpace (Fin n) ↦ Z i ω * Z j ω) =
        fun ω ↦ ∑ p : Fin n, ∑ q : Fin n, I_term i p ω * I_term j q ω := by
      ext ω
      simp only [Z, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hint_pq (p q : Fin n) :
        Integrable (fun ω : MultiWienerSpace (Fin n) ↦ I_term i p ω * I_term j q ω) P :=
      (hI_mem i p).integrable_mul (hI_mem j q)
    rw [hpt, integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q _ ↦ hint_pq p q]
    refine Finset.sum_eq_single p ?_ (fun hnot ↦ absurd (Finset.mem_univ p) hnot)
    intro q _ hne
    exact integral_mul_itoIntegral_ne (continuous_det_kernel G μ α t i p)
      (continuous_det_kernel G μ α t j q) hne.symm t
  rw [hZ_prod_expand]
  have hdiag_int (p : Fin n) :
      (∫ ω, I_term i p ω * I_term j p ω ∂P) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) i p) *
            (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) j p) := by
    rw [(isFilteredPreBrownianReal_multiWienerCoord p).integral_mul_itoIntegral
      (ae_of_all _ (continuous_multiWienerCoord p))
      (brownianIntegrable_noisyConsensusKernel G μ α t i p)
      (brownianIntegrable_noisyConsensusKernel G μ α t j p) t]
    let φ (x : ℝ) : ℝ :=
      (α * (NormedSpace.exp (-((t : ℝ) - x) • L)) i p) *
        (α * (NormedSpace.exp (-((t : ℝ) - x) • L)) j p)
    have hφ_cont : Continuous φ := by
      open scoped Matrix.Norms.Operator in
      have hc1 : Continuous (fun x : ℝ ↦ NormedSpace.exp (-((t : ℝ) - x) • L)) :=
        NormedSpace.exp_continuous.comp
          (((continuous_const.sub continuous_id).neg).smul continuous_const)
      open scoped Matrix.Norms.Operator in
      let evi : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        ContinuousLinearMap.mk
          { toFun := fun M ↦ M i p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      open scoped Matrix.Norms.Operator in
      let evj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        ContinuousLinearMap.mk
          { toFun := fun M ↦ M j p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      open scoped Matrix.Norms.Operator in
      exact (continuous_const.mul (evi.continuous.comp hc1)).mul
        (continuous_const.mul (evj.continuous.comp hc1))
    have hprod_eq :
        (∫ q : ℝ≥0 × MultiWienerSpace (Fin n),
          noisyConsensusKernel G μ α t i p q.1 q.2 *
            noisyConsensusKernel G μ α t j p q.1 q.2 ∂((timeMeasure t).prod P)) =
        ∫ s : ℝ≥0, φ (s : ℝ) ∂(timeMeasure t) := by
      let Fprod : ℝ≥0 × MultiWienerSpace (Fin n) → ℝ := fun q ↦
        noisyConsensusKernel G μ α t i p q.1 q.2 * noisyConsensusKernel G μ α t j p q.1 q.2
      have hint_prod : Integrable Fprod ((timeMeasure t).prod P) :=
        ((brownianIntegrable_noisyConsensusKernel G μ α t i p).memLp_timeMeasure t).integrable_mul
          ((brownianIntegrable_noisyConsensusKernel G μ α t j p).memLp_timeMeasure t)
      change ∫ q, Fprod q ∂((timeMeasure t).prod P) = _
      rw [MeasureTheory.integral_prod Fprod hint_prod]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only [Fprod]
      simp [noisyConsensusKernel, φ, P, L, neg_sub]
    rw [hprod_eq]
    have hmap := map_coe_timeMeasure t
    have hchange :
        (∫ s : ℝ≥0, φ (s : ℝ) ∂(timeMeasure t)) =
          ∫ x : ℝ, φ x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t)) :=
      (integral_map measurable_coe_nnreal_real.aemeasurable
        hφ_cont.aestronglyMeasurable).symm
    rw [hchange, hmap, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  simp_rw [hdiag_int, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hsum_int :
      (∑ p : Fin n, ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
        (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) i p) *
          (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) j p)) =
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
        ∑ p : Fin n,
          (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) i p) *
            (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) j p) := by
    symm
    refine integral_finsetSum Finset.univ fun p _ ↦ ?_
    open scoped Matrix.Norms.Operator in
    have hc1 : Continuous (fun x : ℝ ↦ NormedSpace.exp (-((t : ℝ) - x) • L)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_const.sub continuous_id).neg).smul continuous_const)
    open scoped Matrix.Norms.Operator in
    let evi : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.mk
        { toFun := fun M ↦ M i p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    open scoped Matrix.Norms.Operator in
    let evj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.mk
        { toFun := fun M ↦ M j p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    open scoped Matrix.Norms.Operator in
    have hcont_p : Continuous (fun x : ℝ ↦
        (α * (NormedSpace.exp (-((t : ℝ) - x) • L)) i p) *
          (α * (NormedSpace.exp (-((t : ℝ) - x) • L)) j p)) :=
      (continuous_const.mul (evi.continuous.comp hc1)).mul
        (continuous_const.mul (evj.continuous.comp hc1))
    exact hcont_p.integrableOn_Ioc
  rw [hsum_int]
  have hspec_integrand (s : ℝ) :
      (∑ p : Fin n,
        (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) i p) *
          (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) j p)) =
      ∑ k : Fin n, U i k * U j k * (α ^ 2 * Real.exp (-2 * lam k * ((t : ℝ) - s))) := by
    have hexp_eq := exp_neg_smul_weightedLaplacian_eq hG hμ_symm hμ_pos ((t : ℝ) - s)
    have hprod_mat :
        NormedSpace.exp (-((t : ℝ) - s) • L) * (NormedSpace.exp (-((t : ℝ) - s) • L))ᵀ =
          U * Matrix.diagonal (fun k ↦ Real.exp (-2 * lam k * ((t : ℝ) - s))) * Uᵀ := by
      have hU_orth : Uᵀ * U = 1 :=
        transpose_mul_weightedLapOrthMatrix hG hμ_symm hμ_pos
      calc NormedSpace.exp (-((t : ℝ) - s) • L) * (NormedSpace.exp (-((t : ℝ) - s) • L))ᵀ
          = (U * Matrix.diagonal (fun k ↦ Real.exp (-((t : ℝ) - s) * lam k)) * Uᵀ) *
              (U * Matrix.diagonal (fun k ↦ Real.exp (-((t : ℝ) - s) * lam k)) * Uᵀ)ᵀ := by
            dsimp only [L, U, lam]; rw [hexp_eq]
        _ = U * (Matrix.diagonal (fun k ↦ Real.exp (-((t : ℝ) - s) * lam k)) *
              ((Uᵀ * U) * Matrix.diagonal (fun k ↦ Real.exp (-((t : ℝ) - s) * lam k)))) * Uᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k ↦ Real.exp (-((t : ℝ) - s) * lam k)) *
              Matrix.diagonal (fun k ↦ Real.exp (-((t : ℝ) - s) * lam k))) * Uᵀ := by
            rw [hU_orth, Matrix.one_mul]
        _ = U * Matrix.diagonal (fun k ↦ Real.exp (-2 * lam k * ((t : ℝ) - s))) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            congr 1
            ext k
            rw [← Real.exp_add]
            congr 1
            ring
    have hentry :
        (∑ p : Fin n,
          (NormedSpace.exp (-((t : ℝ) - s) • L)) i p *
            (NormedSpace.exp (-((t : ℝ) - s) • L)) j p) =
        ∑ k : Fin n, U i k * U j k * Real.exp (-2 * lam k * ((t : ℝ) - s)) := by
      have h1 :
          (NormedSpace.exp (-((t : ℝ) - s) • L) * (NormedSpace.exp (-((t : ℝ) - s) • L))ᵀ) i j =
            ∑ p : Fin n,
              (NormedSpace.exp (-((t : ℝ) - s) • L)) i p *
                (NormedSpace.exp (-((t : ℝ) - s) • L)) j p := by
        simp [Matrix.mul_apply]
      have h2 :
          (U * Matrix.diagonal (fun k ↦ Real.exp (-2 * lam k * ((t : ℝ) - s))) * Uᵀ) i j =
            ∑ k : Fin n, U i k * U j k * Real.exp (-2 * lam k * ((t : ℝ) - s)) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← h1, hprod_mat, h2]
    calc ∑ p : Fin n,
          (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) i p) *
            (α * (NormedSpace.exp (-((t : ℝ) - s) • L)) j p)
        = α ^ 2 * ∑ p : Fin n,
            (NormedSpace.exp (-((t : ℝ) - s) • L)) i p *
              (NormedSpace.exp (-((t : ℝ) - s) • L)) j p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = α ^ 2 * ∑ k : Fin n, U i k * U j k * Real.exp (-2 * lam k * ((t : ℝ) - s)) := by
          rw [hentry]
      _ = ∑ k : Fin n, U i k * U j k * (α ^ 2 * Real.exp (-2 * lam k * ((t : ℝ) - s))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hspec_integrand]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (by fun_prop : Continuous fun s : ℝ ↦
      U i k * U j k * (α ^ 2 * Real.exp (-2 * lam k * ((t : ℝ) - s)))).integrableOn_Ioc]
  have hrhs :
      (U * Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) * Uᵀ) i j =
        ∑ k : Fin n, U i k * U j k * asympCovDiag G μ hμ_symm α (t : ℝ) k := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only [U] at hrhs ⊢
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  by_cases hk0 : k = 0
  · subst hk0
    have hlam0 : lam 0 = 0 :=
      weightedLapEigenvalues_zero G hμ_symm fun u v h ↦ (hμ_pos u v h).le
    rw [asympCovDiag_zero]
    simp [lam, hlam0]
  · rw [asympCovDiag_of_ne_zero G μ hμ_symm α (t : ℝ) hk0, asympCovEigenvalue_def]
    have hpos : 0 < lam k := weightedLapEigenvalues_pos_of_ne_zero hG hμ_symm hμ_pos hk0
    rw [intervalIntegral_exp_two_mul_sub hpos]
    dsimp only [lam]
    ring

/-- **Theorem 1**: for any connected graph on `Fin n` (`[NeZero n]`) with
symmetric, strictly positive edge weights, and any $t > 0$, the exact mean vector and covariance
matrix of the continuous-time SDE residual error $\bm{e}(t) = \bm{x}(t) - \gamma\mathbf{1}$ equal
their closed-form spectral expressions and coincide with the $N \to \infty$ limits of the
Euler–Maruyama mean $\bm{\mu}^{(N)}$ and covariance $\bm{\Sigma}^{(N)}$. -/
theorem noisyConsensus_mean_and_cov_eq_em_limit {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (α : ℝ) (c : Fin n → ℝ) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ((fun i ↦ ∫ ω : MultiWienerSpace (Fin n),
        noisyConsensusResidual G μ α c t ω i ∂(multiWienerMeasure (Fin n))) =
      NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
        (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) ∧
    Tendsto (fun N : ℕ ↦ emResidualMean (weightedLaplacian G μ) (emStepSize (t : ℝ) N) c N)
      atTop
      (𝓝 (fun i ↦ ∫ ω : MultiWienerSpace (Fin n),
        noisyConsensusResidual G μ α c t ω i ∂(multiWienerMeasure (Fin n)))) ∧
    ((fun i j ↦ cov[fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i,
        fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω j;
        multiWienerMeasure (Fin n)]) =
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ) ∧
    Tendsto (fun N : ℕ ↦ emResidualCov (weightedLaplacian G μ) α (emStepSize (t : ℝ) N) N)
      atTop
      (𝓝 (fun i j ↦ cov[fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i,
          fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω j;
          multiWienerMeasure (Fin n)])) := by
  have hmean :
      (fun i ↦ ∫ ω : MultiWienerSpace (Fin n),
        noisyConsensusResidual G μ α c t ω i ∂(multiWienerMeasure (Fin n))) =
      NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
        (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp) :=
    funext fun i ↦ integral_noisyConsensusResidual_apply G μ α c t i
  have hcov :
      (fun i j ↦ cov[fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i,
        fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω j;
        multiWienerMeasure (Fin n)]) =
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ :=
    funext fun i ↦ funext fun j ↦
      covariance_noisyConsensusResidual_apply hG hμ_symm hμ_pos α c ht i j
  refine ⟨hmean, ?_, hcov, ?_⟩
  · rw [hmean]
    exact tendsto_emResidualMean hG hμ_symm hμ_pos (t : ℝ) c
  · rw [hcov]
    exact tendsto_emResidualCov hG hμ_symm hμ_pos α ht

end ContinuousMoments

/-! ### 3. Closed-Form MSE Formula (Corollary 1) and Asymptotic MSE -/

section MSEAndAsymptoticMSE

private lemma tendsto_finset_sum_zero {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Initial-state covariance transfer matrix
$\bm{Q}(t) \equiv \exp(-t\bm{L})\bigl(\bm{I} - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\bigr)$
(`meanCovFactor`, Section 4.5). -/
noncomputable def meanCovFactor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (-t • weightedLaplacian G μ) * Matrix.centeringProj (Fin n)

/-- Definitional formula for `meanCovFactor`. -/
theorem meanCovFactor_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (t : ℝ) :
    meanCovFactor G μ t =
      NormedSpace.exp (-t • weightedLaplacian G μ) * Matrix.centeringProj (Fin n) :=
  rfl

/-- Matrix-vector action $\bm{Q}(t)\bm{c} = \exp(-t\bm{L})(\bm{c} - \gamma\mathbf{1})$. -/
theorem meanCovFactor_mulVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (t : ℝ) (c : Fin n → ℝ) :
    meanCovFactor G μ t *ᵥ c =
      NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ
        (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp) := by
  rw [meanCovFactor_def, ← Matrix.mulVec_mulVec,
    ← sub_consensusAvgVec_ofLp_eq_centeringProj_mulVec]
  rfl

/-- Closed-form theoretical mean squared error:
$$\mathsf{MSE}(t) \equiv \alpha^2 t +
\frac{\alpha^2}{2}\sum_{i=2}^n \frac{1 - e^{-2\lambda_i t}}{\lambda_i} +
\mathrm{tr}(\bm{Q}(t)\bm{Q}(t)^\top).$$ -/
noncomputable def noisyConsensusMSE {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i)
    (α t : ℝ) : ℝ :=
  α ^ 2 * t +
    (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
      (1 - Real.exp (-2 * weightedLapEigenvalues G μ hμ_symm i * t)) /
        weightedLapEigenvalues G μ hμ_symm i +
    Matrix.trace (meanCovFactor G μ t * (meanCovFactor G μ t)ᵀ)

/-- Definitional formula for `noisyConsensusMSE`. -/
theorem noisyConsensusMSE_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i)
    (α t : ℝ) :
    noisyConsensusMSE G μ hμ_symm α t =
      α ^ 2 * t +
        (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (1 - Real.exp (-2 * weightedLapEigenvalues G μ hμ_symm i * t)) /
            weightedLapEigenvalues G μ hμ_symm i +
        Matrix.trace (meanCovFactor G μ t * (meanCovFactor G μ t)ᵀ) :=
  rfl

/-- Conditional-on-$\bm{c}$ second moment of the residual error norm
$\mathbb{E}_{\bm{b}}[\|\bm{x}(t) - \gamma\mathbf{1}\|_2^2]$ for any deterministic initial state
$\bm{c} \in \mathbb{R}^n$ and $t > 0$. -/
theorem integral_norm_sq_noisyConsensusResidual_cond {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (α : ℝ) (c : Fin n → ℝ) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ ω : MultiWienerSpace (Fin n),
        (∑ i : Fin n, (noisyConsensusResidual G μ α c t ω i) ^ 2)
      ∂(multiWienerMeasure (Fin n)) =
      α ^ 2 * (t : ℝ) +
        (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (1 - Real.exp (-2 * weightedLapEigenvalues G μ hμ_symm i * (t : ℝ))) /
            weightedLapEigenvalues G μ hμ_symm i +
        ∑ i : Fin n, ((meanCovFactor G μ (t : ℝ) *ᵥ c) i) ^ 2 := by
  let P := multiWienerMeasure (Fin n)
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hmem (i : Fin n) :
      MemLp (fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i) 2 P := by
    have hfun : (fun ω : MultiWienerSpace (Fin n) ↦ noisyConsensusResidual G μ α c t ω i) =
        fun ω ↦ (NormedSpace.exp (-(t : ℝ) • weightedLaplacian G μ) *ᵥ
          (c - (consensusAvgVec (WithLp.toLp 2 c)).ofLp)) i +
          ∑ p : Fin n, (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
            (noisyConsensusKernel G μ α t i p) t ω :=
      funext fun ω ↦ noisyConsensusResidual_eq G μ α c t ω i
    rw [hfun]
    exact (memLp_const _).add (memLp_finsetSum Finset.univ fun p _ ↦
      (isFilteredPreBrownianReal_multiWienerCoord p).memLp_itoIntegral
        (ae_of_all _ (continuous_multiWienerCoord p))
        (brownianIntegrable_noisyConsensusKernel G μ α t i p) t)
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq]
  have hdiag_entry (i : Fin n) :
      (∫ ω : MultiWienerSpace (Fin n), (noisyConsensusResidual G μ α c t ω i) ^ 2 ∂P) =
        (U * Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) * Uᵀ) i i +
          ((meanCovFactor G μ (t : ℝ) *ᵥ c) i) ^ 2 := by
    have hcov := covariance_noisyConsensusResidual_apply hG hμ_symm hμ_pos α c ht i i
    rw [ProbabilityTheory.covariance_eq_sub (hmem i) (hmem i),
      integral_noisyConsensusResidual_apply G μ α c t i, ← meanCovFactor_mulVec] at hcov
    simp only [Pi.mul_apply] at hcov
    have hsq : ∀ ω : MultiWienerSpace (Fin n),
        (noisyConsensusResidual G μ α c t ω i) ^ 2 =
          noisyConsensusResidual G μ α c t ω i * noisyConsensusResidual G μ α c t ω i :=
      fun ω ↦ sq _
    simp_rw [hsq]
    dsimp only [U] at hcov ⊢
    linarith [sq ((meanCovFactor G μ (t : ℝ) *ᵥ c) i)]
  simp_rw [hdiag_entry, Finset.sum_add_distrib]
  have htrace :
      (∑ i : Fin n, (U * Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) * Uᵀ) i i) =
        α ^ 2 * (t : ℝ) +
          (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
            (1 - Real.exp (-2 * lam i * (t : ℝ))) / lam i := by
    have htr_eq :
        (∑ i : Fin n, (U * Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) * Uᵀ) i i) =
          Matrix.trace (U * Matrix.diagonal (asympCovDiag G μ hμ_symm α (t : ℝ)) * Uᵀ) := rfl
    rw [htr_eq, Matrix.trace_mul_cycle,
      transpose_mul_weightedLapOrthMatrix hG hμ_symm hμ_pos, Matrix.one_mul,
      Matrix.trace_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
      asympCovDiag_zero]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [asympCovDiag_of_ne_zero G μ hμ_symm α (t : ℝ) (Finset.ne_of_mem_erase hi),
      asympCovEigenvalue_def]
    dsimp only [lam]
    ring
  rw [htrace]

/-- **Corollary 1**: when the initial state vector
$\bm{c} \sim \mathcal{N}(\bm{0}, \bm{I})$ (`multivariateGaussian 0 1`) is independent of the
driving Wiener process $\bm{b}$, the expected squared Euclidean consensus error at time $t > 0$ is
$$\mathsf{MSE}(t) = \mathbb{E}[\|\bm{x}(t) - \gamma\mathbf{1}\|_2^2] =
\alpha^2 t + \frac{\alpha^2}{2}\sum_{i=2}^n \frac{1 - e^{-2\lambda_i t}}{\lambda_i} +
\mathrm{tr}(\bm{Q}(t)\bm{Q}(t)^\top).$$ -/
theorem integral_norm_sq_noisyConsensusResidual_eq_mse {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (α : ℝ) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ z : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin n),
        (∑ i : Fin n, (noisyConsensusResidual G μ α z.1.ofLp t z.2 i) ^ 2)
      ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod
          (multiWienerMeasure (Fin n))) =
      noisyConsensusMSE G μ hμ_symm α (t : ℝ) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
  let P := multiWienerMeasure (Fin n)
  let Q := meanCovFactor G μ (t : ℝ)
  have hc_mem (p : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x p) 2 ν := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) Matrix.PosSemidef.one (i := p)
    have hmem2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal ((0 : EuclideanSpace ℝ (Fin n)) p)
        ((1 : Matrix (Fin n) (Fin n) ℝ) p p).toNNReal) :=
      memLp_id_gaussianReal 2
    exact hmem2.comp_measurePreserving hmp
  have hc_int (p : Fin n) : ∫ x : EuclideanSpace ℝ (Fin n), x p ∂ν = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) Matrix.PosSemidef.one (i := p)
    have h := hmp.hasLaw.integral_comp (f := id) (by fun_prop)
    dsimp only [ν]
    simpa using h.trans integral_id_gaussianReal
  have hc_prod_int (p q : Fin n) :
      ∫ x : EuclideanSpace ℝ (Fin n), x p * x q ∂ν = if p = q then 1 else 0 := by
    have hcov := covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) Matrix.PosSemidef.one p q
    rw [ProbabilityTheory.covariance_eq_sub (hc_mem p) (hc_mem q), hc_int p, hc_int q] at hcov
    simpa [Matrix.one_apply] using hcov
  have hQ_integrable :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, ((Q *ᵥ x.ofLp) i) ^ 2) ν := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hlin : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (Q *ᵥ x.ofLp) i) 2 ν := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (Q *ᵥ x.ofLp) i) =
          fun x ↦ ∑ p : Fin n, Q i p * x p := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun p _ ↦ (hc_mem p).const_mul (Q i p)
    exact hlin.integrable_sq
  have hprod_integrable :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin n) ↦
          ∑ i : Fin n, (noisyConsensusResidual G μ α z.1.ofLp t z.2 i) ^ 2)
        (ν.prod P) := by
    have hsplit (z : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin n)) :
        (∑ i : Fin n, (noisyConsensusResidual G μ α z.1.ofLp t z.2 i) ^ 2) =
          ∑ i : Fin n,
            ((Q *ᵥ z.1.ofLp) i +
              ∑ p : Fin n, (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
                (noisyConsensusKernel G μ α t i p) t z.2) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [noisyConsensusResidual_eq, ← meanCovFactor_mulVec]
    simp_rw [hsplit]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin n) ↦
        (Q *ᵥ z.1.ofLp) i) 2 (ν.prod P) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin n) ↦
          (Q *ᵥ z.1.ofLp) i) = fun z ↦ ∑ p : Fin n, Q i p * z.1 p := by
        ext z; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun p _ ↦
        ((hc_mem p).comp_measurePreserving MeasureTheory.measurePreserving_fst).const_mul (Q i p)
    have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin n) × MultiWienerSpace (Fin n) ↦
        ∑ p : Fin n, (isFilteredPreBrownianReal_multiWienerCoord p).itoIntegral
          (noisyConsensusKernel G μ α t i p) t z.2) 2 (ν.prod P) :=
      memLp_finsetSum Finset.univ fun p _ ↦
        ((isFilteredPreBrownianReal_multiWienerCoord p).memLp_itoIntegral
          (ae_of_all _ (continuous_multiWienerCoord p))
          (brownianIntegrable_noisyConsensusKernel G μ α t i p) t).comp_measurePreserving
          MeasureTheory.measurePreserving_snd
    exact (h1.add h2).integrable_sq
  rw [MeasureTheory.integral_prod _ hprod_integrable]
  have hcond_fn :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ ω : MultiWienerSpace (Fin n),
          ∑ i : Fin n, (noisyConsensusResidual G μ α x.ofLp t ω i) ^ 2 ∂P) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        (α ^ 2 * (t : ℝ) +
          (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
            (1 - Real.exp (-2 * weightedLapEigenvalues G μ hμ_symm i * (t : ℝ))) /
              weightedLapEigenvalues G μ hμ_symm i) +
          ∑ i : Fin n, ((Q *ᵥ x.ofLp) i) ^ 2 :=
    funext fun x ↦ integral_norm_sq_noisyConsensusResidual_cond hG hμ_symm hμ_pos α x.ofLp ht
  rw [hcond_fn]
  let C_det : ℝ :=
    α ^ 2 * (t : ℝ) +
      (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (1 - Real.exp (-2 * weightedLapEigenvalues G μ hμ_symm i * (t : ℝ))) /
          weightedLapEigenvalues G μ hμ_symm i
  rw [integral_add (integrable_const C_det) hQ_integrable, integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun i _ ↦ ?_]
  swap
  · have hlin : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (Q *ᵥ x.ofLp) i) 2 ν := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (Q *ᵥ x.ofLp) i) =
          fun x ↦ ∑ p : Fin n, Q i p * x p := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun p _ ↦ (hc_mem p).const_mul (Q i p)
    exact hlin.integrable_sq
  have hQ_trace :
      (∑ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), ((Q *ᵥ x.ofLp) i) ^ 2 ∂ν) =
        Matrix.trace (Q * Qᵀ) := by
    have htr : Matrix.trace (Q * Qᵀ) = ∑ i : Fin n, ∑ p : Fin n, Q i p ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [htr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_pq (p q : Fin n) :
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (Q i p * Q i q) * (x p * x q)) ν :=
      ((hc_mem p).integrable_mul (hc_mem q)).const_mul _
    have hsq_fn :
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ((Q *ᵥ x.ofLp) i) ^ 2) =
        fun x ↦ ∑ p : Fin n, ∑ q : Fin n, (Q i p * Q i q) * (x p * x q) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsq_fn, integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun q _ ↦ hint_pq p q]
    refine (Finset.sum_eq_single p ?_ (fun hnot ↦ absurd (Finset.mem_univ p) hnot)).trans ?_
    · intro q _ hne
      rw [integral_const_mul, hc_prod_int p q, ite_eq_right fun h ↦ absurd h hne.symm, mul_zero]
    · rw [integral_const_mul, hc_prod_int p p, ite_eq_left rfl]
      ring
  rw [hQ_trace, noisyConsensusMSE_def]

/-- Asymptotic mean squared error (`\label{AMSE}`, Section 4.5):
$$\mathsf{AMSE}(t) \equiv \alpha^2 t + \frac{\alpha^2}{2}\sum_{i=2}^n \frac{1}{\lambda_i}.$$ -/
noncomputable def asymptoticMSE {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i)
    (α t : ℝ) : ℝ :=
  α ^ 2 * t +
    (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
      (weightedLapEigenvalues G μ hμ_symm i)⁻¹

/-- Definitional formula for `asymptoticMSE`. -/
theorem asymptoticMSE_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i)
    (α t : ℝ) :
    asymptoticMSE G μ hμ_symm α t =
      α ^ 2 * t +
        (α ^ 2 / 2) * ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (weightedLapEigenvalues G μ hμ_symm i)⁻¹ :=
  rfl

/-- **Asymptotic convergence of MSE to AMSE (`\label{AMSE}`, Section 4.5)**: on any connected graph
on `Fin n` (`[NeZero n]`) with symmetric, strictly positive edge weights,
$$\lim_{t \to \infty} \bigl(\mathsf{MSE}(t) - \mathsf{AMSE}(t)\bigr) = 0.$$ -/
theorem tendsto_noisyConsensusMSE_sub_asymptoticMSE {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) (α : ℝ) :
    Tendsto (fun t : ℝ ↦ noisyConsensusMSE G μ hμ_symm α t - asymptoticMSE G μ hμ_symm α t)
      atTop (𝓝 0) := by
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hdiff (t : ℝ) :
      noisyConsensusMSE G μ hμ_symm α t - asymptoticMSE G μ hμ_symm α t =
        -(α ^ 2 / 2) *
          (∑ i ∈ Finset.univ.erase (0 : Fin n), Real.exp (-2 * lam i * t) / lam i) +
          Matrix.trace (meanCovFactor G μ t * (meanCovFactor G μ t)ᵀ) := by
    rw [noisyConsensusMSE_def, asymptoticMSE_def]
    have hsum :
        (∑ i ∈ Finset.univ.erase (0 : Fin n), (1 - Real.exp (-2 * lam i * t)) / lam i) -
          (∑ i ∈ Finset.univ.erase (0 : Fin n), (lam i)⁻¹) =
        -(∑ i ∈ Finset.univ.erase (0 : Fin n), Real.exp (-2 * lam i * t) / lam i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_div, one_div]
      ring
    dsimp only [lam] at hsum ⊢
    linear_combination (α ^ 2 / 2) * hsum
  simp_rw [hdiff]
  have hexp_lim :
      Tendsto
        (fun t : ℝ ↦
          -(α ^ 2 / 2) *
            (∑ i ∈ Finset.univ.erase (0 : Fin n), Real.exp (-2 * lam i * t) / lam i))
        atTop (𝓝 0) := by
    have hsum_lim :
        Tendsto
          (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase (0 : Fin n), Real.exp (-2 * lam i * t) / lam i)
          atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.univ.erase (0 : Fin n)) fun i hi ↦ ?_
      have hpos : 0 < lam i :=
        weightedLapEigenvalues_pos_of_ne_zero hG hμ_symm hμ_pos (Finset.ne_of_mem_erase hi)
      have hlin : Tendsto (fun t : ℝ ↦ -2 * lam i * t) atTop atBot := by
        have h1 := Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const (show 0 < 2 * lam i by positivity) Filter.tendsto_id)
        exact h1.congr fun t ↦ by simp; ring
      simpa using (Real.tendsto_exp_atBot.comp hlin).div_const (lam i)
    simpa using hsum_lim.const_mul (-(α ^ 2 / 2))
  have hQ_lim :
      Tendsto (fun t : ℝ ↦ Matrix.trace (meanCovFactor G μ t * (meanCovFactor G μ t)ᵀ))
        atTop (𝓝 0) := by
    have htr_eq (t : ℝ) :
        Matrix.trace (meanCovFactor G μ t * (meanCovFactor G μ t)ᵀ) =
          ∑ i : Fin n, ∑ j : Fin n, (meanCovFactor G μ t i j) ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, sq]
    simp_rw [htr_eq]
    refine tendsto_finset_sum_zero Finset.univ fun i _ ↦ ?_
    refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
    let e_j : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
    have hcol (t : ℝ) : meanCovFactor G μ t i j = (meanCovFactor G μ t *ᵥ e_j) i := by
      simp [Matrix.mulVec, dotProduct, e_j]
    have hlim_col :
        Tendsto (fun t : ℝ ↦ (meanCovFactor G μ t *ᵥ e_j) i) atTop (𝓝 0) := by
      have hvec := tendsto_exp_neg_smul_weightedLaplacian_mulVec hG hμ_symm hμ_pos
        (e_j - (consensusAvgVec (WithLp.toLp 2 e_j)).ofLp)
      have hrew :
          (fun t : ℝ ↦ (meanCovFactor G μ t *ᵥ e_j) i) =
            fun t : ℝ ↦ (NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ
              (e_j - (consensusAvgVec (WithLp.toLp 2 e_j)).ofLp)) i := by
        ext t; rw [meanCovFactor_mulVec]
      rw [hrew]
      have hcomp := tendsto_pi_nhds.mp hvec i
      have hzero_vec :
          consensusAvgVec (WithLp.toLp 2 (e_j - (consensusAvgVec (WithLp.toLp 2 e_j)).ofLp)) =
            0 := by
        have hsub :
            WithLp.toLp 2 (e_j - (consensusAvgVec (WithLp.toLp 2 e_j)).ofLp) =
              WithLp.toLp 2 e_j - consensusAvgVec (WithLp.toLp 2 e_j) := rfl
        rw [hsub, consensusAvgVec_def, consensusAvg_sub, consensusAvg_consensusAvgVec,
          sub_self, zero_smul]
      rw [hzero_vec] at hcomp
      exact hcomp
    simp_rw [hcol]
    simpa using hlim_col.pow 2
  simpa using hexp_lim.add hQ_lim

end MSEAndAsymptoticMSE

/-! ### 4. Intended-Domain Non-Vacuity Witness on `Fin 3` -/

section Witness

/-- Non-complete, non-uniformly weighted connected witness on `Fin 3`: the 3-vertex path
`0 — 1 — 2` with distinct edge weights `μ 0 1 = 1` and `μ 1 2 = 2`, noise intensity `α = 1`,
and horizon `t = 1` satisfies all standing hypotheses of Theorem 1,
Corollary 1, and asymptotic MSE convergence. -/
theorem noisyConsensus_path3_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (μ : Fin 3 → Fin 3 → ℝ)
      (hμ_symm : ∀ i j, μ i j = μ j i),
      G.Connected ∧ (∀ i j, G.Adj i j → 0 < μ i j) ∧ ¬ G.Adj 0 2 ∧
        (∫ z : EuclideanSpace ℝ (Fin 3) × MultiWienerSpace (Fin 3),
            (∑ i : Fin 3, (noisyConsensusResidual G μ 1 z.1.ofLp 1 z.2 i) ^ 2)
          ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
              (multiWienerMeasure (Fin 3)))) =
          noisyConsensusMSE G μ hμ_symm 1 1 ∧
        Tendsto (fun t : ℝ ↦ noisyConsensusMSE G μ hμ_symm 1 t - asymptoticMSE G μ hμ_symm 1 t)
          atTop (𝓝 0) := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j ↦ (i.val + 1 = j.val)
  classical
  let μ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 2
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have hn02 : ¬ G.Adj 0 2 := by simp [G]
  have hG : G.Connected := ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable,
      h01.symm.reachable, .refl _, h12.reachable,
      h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, .refl _]⟩
  have hμ_symm : ∀ i j, μ i j = μ j i := fun i j ↦ by
    dsimp [μ]; split_ifs with h1 h2 <;> tauto
  have hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j := fun i j _ ↦ by
    dsimp [μ]; split_ifs <;> norm_num
  have ht : 0 < ((1 : ℝ≥0) : ℝ) := zero_lt_one
  exact ⟨G, inferInstance, μ, hμ_symm, hG, hμ_pos, hn02,
    integral_norm_sq_noisyConsensusResidual_eq_mse hG hμ_symm hμ_pos 1 ht,
    tendsto_noisyConsensusMSE_sub_asymptoticMSE hG hμ_symm hμ_pos 1⟩

end Witness

end Papers.arxiv_2303_17083
