module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v2), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04083.GossipMixing
public import Papers.arxiv_2302_04083.LocalDrift
public import Papers.arxiv_2302_04083.RoundDescent

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-Gossip Asymptotics, Consensus Recurrences, and Repaired Convergence Theorem

Large-`Q` asymptotics of multi-gossip consensus factors, stochastic consensus MSE recurrences,
and repaired non-convex convergence theorems for `DFedSAM` and `DFedSAM-MGS` in
`arXiv:2302.04083v2` (*Improving the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.tendsto_sharpConsensusFactor_atTop`,
  `Papers.arxiv_2302_04083.tendsto_phiMetric_atTop`: asymptotic limits of the sharp consensus
  factor `λ^(2Q) / (1 - λ^Q)^2 → 0` and topology metric `Φ(λ, m, Q) → 1` as `Q → ∞`.
* `Papers.arxiv_2302_04083.dfedSAMMGS_consensusMSE_succ_le`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_consensusMSE_le_unrolled`,
  `Papers.arxiv_2302_04083.dfedSAM_consensusMSE_le_unrolled`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_consensusMSE_le_of_bdd`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_consensusMSE_le_of_bdd_phiMetric`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_consensusMSE_sum_le`: repaired stochastic consensus
  recurrences under consensus initialization `IsConsensusInit x₀`.
* `Papers.arxiv_2302_04083.dfedSAMMGS_convergence_avg`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_convergence`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_convergence_phiMetric`,
  `Papers.arxiv_2302_04083.dfedSAM_convergence`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_convergence_Icc`,
  `Papers.arxiv_2302_04083.dfedSAMMGS_convergence_Icc_phiMetric`,
  `Papers.arxiv_2302_04083.dfedSAM_convergence_Icc`: repaired non-convex convergence bounds for
  `DFedSAM-MGS` and single-gossip `DFedSAM`.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Multi-gossip asymptotics in Remark `\label{re:MGS}` (`main.tex:489-492`):
  `tendsto_sharpConsensusFactor_atTop`, `tendsto_phiMetric_atTop`.
* Repaired consensus error bounds in Lemmas `\label{bounded_e_x}` and `\label{bounded_e_x_MG}`
  (`main.tex:854-999`): `dfedSAMMGS_consensusMSE_succ_le`, `dfedSAMMGS_consensusMSE_le_unrolled`,
  `dfedSAM_consensusMSE_le_unrolled`, `dfedSAMMGS_consensusMSE_le_of_bdd`,
  `dfedSAMMGS_consensusMSE_le_of_bdd_phiMetric`, `dfedSAMMGS_consensusMSE_sum_le`.
* Repaired convergence theorem `\label{th:conve_DFedSAM}` (`main.tex:382-407`, Appendix
  `\label{sec:conve_DFedSAM}` at `main.tex:1000-1246`): `dfedSAMMGS_convergence_avg`,
  `dfedSAMMGS_convergence`, `dfedSAMMGS_convergence_phiMetric`, `dfedSAM_convergence`,
  `dfedSAMMGS_convergence_Icc`, `dfedSAMMGS_convergence_Icc_phiMetric`,
  `dfedSAM_convergence_Icc`.

## Formalization notes

In `arXiv:2302.04083v2`, Theorem `\label{th:conve_DFedSAM}` and Lemmas `\label{bounded_e_x}` and
`\label{bounded_e_x_MG}` drop the consensus initialization hypothesis `IsConsensusInit x₀`, omit
the network-coupled step-size condition `1 - λ ≫ η K L` needed to absorb the consensus coupling,
and drop the consensus-drift term from the linear round-descent error. Here every convergence
result assumes `IsConsensusInit x₀` and the coupled step-size condition, and retains the full
repaired consensus-error dependence. See `Papers/arxiv_2302_04083/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open Filter MeasureTheory Topology
open scoped Matrix BigOperators

/-! ### 1. Multi-gossip topology asymptotics -/

section MultiGossipAsymptotics

/-- For `lam ∈ [0, 1)`, the sharp multi-gossip consensus factor
`lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2` converges to `0` as `Q → ∞`. -/
theorem tendsto_sharpConsensusFactor_atTop {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Tendsto (fun Q : ℕ ↦ lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2) atTop (𝓝 0) := by
  have hlam : Tendsto (fun Q : ℕ ↦ lam ^ Q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hnum : Tendsto (fun Q : ℕ ↦ lam ^ (2 * Q)) atTop (𝓝 0) := by
    have heq : (fun Q : ℕ ↦ lam ^ (2 * Q)) = fun Q : ℕ ↦ (lam ^ Q) ^ 2 := by
      ext Q; rw [mul_comm 2 Q, pow_mul]
    rw [heq]
    simpa using hlam.pow 2
  have hden : Tendsto (fun Q : ℕ ↦ (1 - lam ^ Q) ^ 2) atTop (𝓝 1) := by
    have h1sub : Tendsto (fun Q : ℕ ↦ 1 - lam ^ Q) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hlam
    simpa using h1sub.pow 2
  have hdiv : Tendsto (fun Q : ℕ ↦ lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2) atTop (𝓝 (0 / 1)) :=
    hnum.div hden one_ne_zero
  simpa using hdiv

/-- For `lam ∈ [0, 1)` and `2 ≤ m`, the multi-gossip topology metric `phiMetric lam m Q` converges
to `1` as `Q → ∞`. -/
theorem tendsto_phiMetric_atTop {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun Q : ℕ ↦ phiMetric lam m Q) atTop (𝓝 1) := by
  have hlam : Tendsto (fun Q : ℕ ↦ lam ^ Q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hnum : Tendsto (fun Q : ℕ ↦ lam ^ Q + 1) atTop (𝓝 1) := by
    simpa using hlam.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hsec : Tendsto (fun Q : ℕ ↦ (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2) atTop (𝓝 1) := by
    have hden : Tendsto (fun Q : ℕ ↦ (1 - lam ^ Q) ^ 2) atTop (𝓝 1) := by
      have h1sub : Tendsto (fun Q : ℕ ↦ 1 - lam ^ Q) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub hlam
      simpa using h1sub.pow 2
    have hdiv : Tendsto (fun Q : ℕ ↦ (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2) atTop (𝓝 (1 / 1)) :=
      hnum.div hden one_ne_zero
    simpa using hdiv
  have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  have hm1 : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m))
  have hpow : Tendsto (fun Q : ℕ ↦ ((m : ℝ)⁻¹) ^ (2 * (Q - 1))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun Q : ℕ ↦ 2 * (Q - 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1).comp hexp
  have hfirst : Tendsto (fun Q : ℕ ↦
      (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1)))) atTop (𝓝 0) := by
    have heq : (fun Q : ℕ ↦ (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1)))) =
        fun Q : ℕ ↦ ((lam ^ Q + 1) / (1 - lam) ^ 2) * ((m : ℝ)⁻¹) ^ (2 * (Q - 1)) := by
      ext Q
      rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
    rw [heq]
    simpa using (hnum.div_const ((1 - lam) ^ 2)).mul hpow
  have hphi : (fun Q : ℕ ↦ phiMetric lam m Q) =
      fun Q : ℕ ↦ (lam ^ Q + 1) / ((1 - lam) ^ 2 * (m : ℝ) ^ (2 * (Q - 1))) +
        (lam ^ Q + 1) / (1 - lam ^ Q) ^ 2 := by
    ext Q; exact phiMetric_def lam m Q
  rw [hphi]
  simpa using hfirst.add hsec

end MultiGossipAsymptotics

/-! ### 2. Repaired stochastic consensus recurrences -/

section ConsensusRecurrences

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- One-round expected consensus MSE recurrence for `DFedSAM-MGS`:
`E_x(t + 1) ≤ λ ^ Q * E_x(t) + (λ ^ Q) ^ 2 / (1 - λ ^ Q) * clientRoundMSE(t)`. -/
theorem dfedSAMMGS_consensusMSE_succ_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ : 1 ≤ Q) (hW : IsGossipMatrix G W)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) :
    consensusMSE μ W F η ρ K Q ξ x₀ (t + 1) ≤
      spectralParam hW ^ Q * consensusMSE μ W F η ρ K Q ξ x₀ t +
        (spectralParam hW ^ Q) ^ 2 / (1 - spectralParam hW ^ Q) *
          clientRoundMSE μ W F η ρ K Q ξ x₀ t := by
  let q : ℝ := spectralParam hW ^ Q
  let x : Ω → Fin m → EuclideanSpace ℝ (Fin d) := dfedSAMMGSRun W F η ρ K Q ξ x₀ t
  let x1 : Ω → Fin m → EuclideanSpace ℝ (Fin d) := dfedSAMMGSRun W F η ρ K Q ξ x₀ (t + 1)
  let z : Ω → Fin m → EuclideanSpace ℝ (Fin d) := fun ω ↦
    localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω) (x ω) t
  have hxL2 := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hx1L2 := memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ (t + 1)
  have hxbarL2 := memLp_avgModel_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hx1barL2 := memLp_avgModel_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ (t + 1)
  have hyL2 := memLp_localSAMIter hs hv hξ W η ρ K Q x₀ t
  have hint1 : ∀ i : Fin m, Integrable (fun ω ↦ ‖x1 ω i - avgModel (x1 ω)‖ ^ 2) μ := fun i ↦
    ((hx1L2 i).sub hx1barL2).integrable_norm_pow (by decide)
  have hint0 : ∀ i : Fin m, Integrable (fun ω ↦ ‖x ω i - avgModel (x ω)‖ ^ 2) μ := fun i ↦
    ((hxL2 i).sub hxbarL2).integrable_norm_pow (by decide)
  have hintz : ∀ i : Fin m, Integrable (fun ω ↦ ‖z ω i - x ω i‖ ^ 2) μ := fun i ↦ by
    have hzeq : (fun ω ↦ z ω i) = fun ω ↦
        localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (x ω) t i K :=
      funext fun ω ↦ localSAMOut_apply ..
    exact (((hzeq ▸ hyL2 i K).sub (hxL2 i))).integrable_norm_pow (by decide)
  have hrhs_int : Integrable (fun ω ↦
      q * (∑ i : Fin m, ‖x ω i - avgModel (x ω)‖ ^ 2) +
        q ^ 2 / (1 - q) * (∑ i : Fin m, ‖z ω i - x ω i‖ ^ 2)) μ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint0 i).const_mul q).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hintz i).const_mul (q ^ 2 / (1 - q)))
  have hpt : ∀ ω : Ω,
      ∑ i : Fin m, ‖x1 ω i - avgModel (x1 ω)‖ ^ 2 ≤
        q * (∑ i : Fin m, ‖x ω i - avgModel (x ω)‖ ^ 2) +
          q ^ 2 / (1 - q) * (∑ i : Fin m, ‖z ω i - x ω i‖ ^ 2) := fun ω ↦ by
    have hx1eq : x1 ω = multiGossipIter W (z ω) Q := by
      simp [x1, x, z, dfedSAMMGSRun_apply, dfedSAMMGSTraj_succ]
    rw [hx1eq]
    exact sum_norm_multiGossipIter_step_sq_le hW hQ (x ω) (z ω)
  have hmono := integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint1 i) hrhs_int hpt
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint1 i,
    integral_add ((integrable_finsetSum Finset.univ fun i _ ↦ hint0 i).const_mul q)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hintz i).const_mul (q ^ 2 / (1 - q))),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hint0 i,
    integral_finsetSum Finset.univ fun i _ ↦ hintz i] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [consensusMSE_def, consensusMSE_def, clientRoundMSE_def]
  change (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖x1 ω i - avgModel (x1 ω)‖ ^ 2 ∂μ ≤
    q * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖x ω i - avgModel (x ω)‖ ^ 2 ∂μ) +
      q ^ 2 / (1 - q) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖z ω i - x ω i‖ ^ 2 ∂μ)
  linarith

/-- Unrolled consensus MSE bound for `DFedSAM-MGS` under consensus initialization. -/
theorem dfedSAMMGS_consensusMSE_le_unrolled {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ : 1 ≤ Q) (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) :
    consensusMSE μ W F η ρ K Q ξ x₀ t ≤
      spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) *
        ∑ j ∈ Finset.range t,
          (spectralParam hW ^ Q) ^ (t - 1 - j) * clientRoundMSE μ W F η ρ K Q ξ x₀ j := by
  have hunroll := consensus_recurrence_unroll
    (pow_nonneg (spectralParam_nonneg hW) Q)
    (consensusMSE_zero_of_isConsensusInit μ W F η ρ K Q ξ hx₀)
    (dfedSAMMGS_consensusMSE_succ_le hQ hW hs hv hξ) t
  rwa [← pow_mul, mul_comm Q 2] at hunroll

/-- Unrolled consensus MSE bound for single-gossip `DFedSAM` (`Q = 1`) under consensus
initialization. -/
theorem dfedSAM_consensusMSE_le_unrolled {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g η ρ : ℝ} {K : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) :
    consensusMSE μ W F η ρ K 1 ξ x₀ t ≤
      spectralParam hW ^ 2 / (1 - spectralParam hW) *
        ∑ j ∈ Finset.range t,
          spectralParam hW ^ (t - 1 - j) * clientRoundMSE μ W F η ρ K 1 ξ x₀ j := by
  simpa using dfedSAMMGS_consensusMSE_le_unrolled (Q := 1) le_rfl hW hx₀ hs hv hξ t

/-- Uniform consensus MSE bound via the sharp consensus factor `λ^(2Q) / (1 - λ^Q)^2` when all
prior client round update energies are bounded by `C`. -/
theorem dfedSAMMGS_consensusMSE_le_of_bdd {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ : 1 ≤ Q) (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ j < t, clientRoundMSE μ W F η ρ K Q ξ x₀ j ≤ C) :
    consensusMSE μ W F η ρ K Q ξ x₀ t ≤
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) * C := by
  have hq0 : 0 ≤ spectralParam hW ^ Q := pow_nonneg (spectralParam_nonneg hW) Q
  have hq1 : spectralParam hW ^ Q < 1 :=
    pow_lt_one₀ (spectralParam_nonneg hW) (spectralParam_lt_one hW) (by omega)
  have hbdd := consensus_recurrence_le_of_bdd hq0 hq1
    (consensusMSE_zero_of_isConsensusInit μ W F η ρ K Q ξ hx₀)
    (dfedSAMMGS_consensusMSE_succ_le hQ hW hs hv hξ) t hC hB
  rwa [← pow_mul, mul_comm Q 2] at hbdd

/-- Uniform consensus MSE bound in terms of `phiMetric (spectralParam hW) m Q` when all prior
client round update energies are bounded by `C`. -/
theorem dfedSAMMGS_consensusMSE_le_of_bdd_phiMetric {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ : 1 ≤ Q) (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ j < t, clientRoundMSE μ W F η ρ K Q ξ x₀ j ≤ C) :
    consensusMSE μ W F η ρ K Q ξ x₀ t ≤ phiMetric (spectralParam hW) m Q * C := by
  have h1 := dfedSAMMGS_consensusMSE_le_of_bdd hQ hW hx₀ hs hv hξ t hC hB
  have h2 := pow_two_mul_div_le_phiMetric (spectralParam_nonneg hW) (spectralParam_lt_one hW) m hQ
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hC)

/-- Horizon-sum consensus MSE bound over `t ∈ Finset.range T`. -/
theorem dfedSAMMGS_consensusMSE_sum_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g η ρ : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hQ : 1 ≤ Q) (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (T : ℕ) :
    ∑ t ∈ Finset.range T, consensusMSE μ W F η ρ K Q ξ x₀ t ≤
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
        ∑ t ∈ Finset.range T, clientRoundMSE μ W F η ρ K Q ξ x₀ t := by
  have hq0 : 0 ≤ spectralParam hW ^ Q := pow_nonneg (spectralParam_nonneg hW) Q
  have hq1 : spectralParam hW ^ Q < 1 :=
    pow_lt_one₀ (spectralParam_nonneg hW) (spectralParam_lt_one hW) (by omega)
  have hsum := consensus_recurrence_sum_le hq0 hq1
    (consensusMSE_zero_of_isConsensusInit μ W F η ρ K Q ξ hx₀)
    (consensusMSE_nonneg μ W F η ρ K Q ξ x₀)
    (clientRoundMSE_nonneg μ W F η ρ K Q ξ x₀)
    (dfedSAMMGS_consensusMSE_succ_le hQ hW hs hv hξ) T
  rwa [← pow_mul, mul_comm Q 2] at hsum

end ConsensusRecurrences

/-! ### 3. Repaired non-convex convergence theorems -/

section ConvergenceBounds

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

private theorem expectedGlobalObj_ge_of_isLowerBoundedBy
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {W : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (t : ℕ) :
    fStar ≤ expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t := by
  have hint := integrable_globalObj_avgModel hs hv hξ W η ρ K Q x₀ t
  have hmono := integral_mono (integrable_const fStar) hint fun ω ↦
    isLowerBoundedBy_iff.mp hlow (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω))
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  rwa [expectedGlobalObj_def]

private theorem inf'_le_inv_card_mul_sum {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ) :
    s.inf' hs f ≤ (s.card : ℝ)⁻¹ * ∑ t ∈ s, f t := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hsum : (s.card : ℝ) * s.inf' hs f ≤ ∑ t ∈ s, f t := by
    calc (s.card : ℝ) * s.inf' hs f = ∑ _t ∈ s, s.inf' hs f := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ s, f t := Finset.sum_le_sum fun t ht ↦ Finset.inf'_le f ht
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
  rwa [inv_mul_cancel_left₀ hcard.ne'] at hmul

private theorem stepSize_poly_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10) :
    ε ^ 2 ≤ 1 / 100 ∧
      16 * ε ^ 2 * (1 + 4 * ε) ≤ 28 / 125 ∧
      (1 + 4 * ε) * (2 + 30 * ε ^ 2) ≤ 4 ∧
      (14 / 5 : ℝ) * 8 * ε ^ 2 ≤ 28 / 125 := by
  have hε_sq : ε ^ 2 ≤ 1 / 100 := by nlinarith
  have h1 : 16 * ε ^ 2 * (1 + 4 * ε) ≤ 28 / 125 := by nlinarith
  have h2 : (1 + 4 * ε) * (2 + 30 * ε ^ 2) ≤ 4 := by nlinarith
  have h3 : (14 / 5 : ℝ) * 8 * ε ^ 2 ≤ 28 / 125 := by nlinarith
  exact ⟨hε_sq, h1, h2, h3⟩

private theorem sum_expectedGradNormSq_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hW : IsGossipMatrix G W) (hₓ₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) ≤ 1)
    (T : ℕ) :
    (1 / 16 : ℝ) * (η * (K : ℝ)) *
        (∑ t ∈ Finset.range T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t) ≤
      (globalObj 𝒟 F (avgModel x₀) - fStar) +
      (T : ℝ) * (η * (K : ℝ)) * (
        (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 +
        2 * η * L * σ_l ^ 2 +
        9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
        (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
          (64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
           24 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
           64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) := by
  have hL : 0 ≤ L := (isSampleLipschitzSmooth_iff.mp hs).1
  have hσl : 0 ≤ σ_l := (hasBoundedVariance_iff.mp hv).1
  have hσg : 0 ≤ σ_g := (hasBoundedVariance_iff.mp hv).2.1
  let ε : ℝ := η * (K : ℝ) * L
  let ψ : ℝ := spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2
  let Cloc : ℝ := 8 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ ^ 2 +
    3 * (K : ℝ) * η ^ 2 * σ_l ^ 2 + 8 * (K : ℝ) ^ 2 * η ^ 2 * σ_g ^ 2
  let SE : ℝ := ∑ t ∈ Finset.range T, consensusMSE μ W F η ρ K Q ξ x₀ t
  let SZ : ℝ := ∑ t ∈ Finset.range T, clientRoundMSE μ W F η ρ K Q ξ x₀ t
  let SG : ℝ := ∑ t ∈ Finset.range T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg hη0.le (Nat.cast_nonneg K)) hL
  obtain ⟨hε_sq, hε_c1G, hε_E, hε_rho⟩ := stepSize_poly_bounds hε0 hη
  have hψ0 : 0 ≤ ψ := div_nonneg (pow_nonneg (spectralParam_nonneg hW) _) (sq_nonneg _)
  have hCloc0 : 0 ≤ Cloc := by dsimp [Cloc]; positivity
  have hSE0 : 0 ≤ SE := Finset.sum_nonneg fun t _ ↦ consensusMSE_nonneg ..
  have hSG0 : 0 ≤ SG := Finset.sum_nonneg fun t _ ↦ expectedGradNormSq_nonneg ..
  have hnet_eps : 1024 * (ε ^ 2 * ψ) ≤ 1 := by
    have heq : ε ^ 2 * ψ = η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
        (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) := by
      dsimp only [ε, ψ]; ring
    linarith [hη_net]
  have hεψ0 : 0 ≤ ε ^ 2 * ψ := mul_nonneg (sq_nonneg ε) hψ0
  have hSZ_le : SZ ≤ (T : ℝ) * Cloc + 15 * ε ^ 2 * SE + 8 * (K : ℝ) ^ 2 * η ^ 2 * SG := by
    have hpt : ∀ t ∈ Finset.range T, clientRoundMSE μ W F η ρ K Q ξ x₀ t ≤
        Cloc + 15 * ε ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
          8 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := fun t _ ↦ by
      have hc := clientRoundMSE_le hm hρ hη0 hη hs hv hξ t (W := W) (Q := Q) (x₀ := x₀)
      have h1 : 15 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 = 15 * ε ^ 2 := by dsimp [ε]; ring
      dsimp only [Cloc]
      linarith
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    exact hsum
  have hSE_rec : SE ≤ ψ * SZ := dfedSAMMGS_consensusMSE_sum_le hQ hW hₓ₀ hs hv hξ T
  have hSE_mul := hSE_rec.trans (mul_le_mul_of_nonneg_left hSZ_le hψ0)
  have hSE_unfold : SE ≤ (T : ℝ) * ψ * Cloc +
      15 * (ε ^ 2 * ψ) * SE + 8 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG := by
    linarith [show ψ * ((T : ℝ) * Cloc + 15 * ε ^ 2 * SE + 8 * (K : ℝ) ^ 2 * η ^ 2 * SG) =
      (T : ℝ) * ψ * Cloc + 15 * (ε ^ 2 * ψ) * SE +
        8 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG by ring]
  have hSE_abs : 15 * (ε ^ 2 * ψ) * SE ≤ (1 / 2 : ℝ) * SE :=
    mul_le_mul_of_nonneg_right (by linarith) hSE0
  have hSE_bound : SE ≤ 2 * (T : ℝ) * ψ * Cloc + 16 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG := by
    linarith
  have hround : ∀ t : ℕ,
      expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ (t + 1) -
          expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t ≤
        -(22 / 125 : ℝ) * (η * (K : ℝ)) * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
        4 * (η * (K : ℝ) * L ^ 2) * consensusMSE μ W F η ρ K Q ξ x₀ t +
        (η * (K : ℝ)) * (
          (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 +
          2 * η * L * σ_l ^ 2 +
          9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
          24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
    intro t
    have hdesc := expectedGlobalObj_succ_le hm hK hW hρ hη0 hs hv hξ t
      (Q := Q) (x₀ := x₀)
    have hloc_sum : ∑ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k ≤
        (K : ℝ) * Cloc + 15 * (K : ℝ) * ε ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
          8 * (K : ℝ) ^ 3 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
      have hpt : ∀ k ∈ Finset.range K, localIterMSE μ W F η ρ K Q ξ x₀ t k ≤
          Cloc + 15 * ε ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
            8 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := fun k hk ↦ by
        have h1 := localIterMSE_le hm hρ hη0 hη hs hv hξ t (Finset.mem_range.mp hk).le
          (W := W) (Q := Q) (x₀ := x₀)
        have h2 : 15 * (K : ℝ) ^ 2 * η ^ 2 * L ^ 2 = 15 * ε ^ 2 := by dsimp [ε]; ring
        dsimp only [Cloc]
        linarith
      have hsum := (Finset.sum_le_sum hpt).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      linarith [show (K : ℝ) * (Cloc + 15 * ε ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
          8 * (K : ℝ) ^ 2 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t) =
        (K : ℝ) * Cloc + 15 * (K : ℝ) * ε ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
          8 * (K : ℝ) ^ 3 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t by ring]
    let c1 : ℝ := 2 * η * L ^ 2 + 8 * η ^ 2 * (K : ℝ) * L ^ 3
    have hc1_nn : 0 ≤ c1 := by dsimp [c1]; positivity
    have hc1_mul := mul_le_mul_of_nonneg_left hloc_sum hc1_nn
    have hc1_eq : c1 = 2 * η * L ^ 2 * (1 + 4 * ε) := by dsimp [c1, ε]; ring
    have hc1_G : c1 * (8 * (K : ℝ) ^ 3 * η ^ 2) ≤ (28 / 125 : ℝ) * (η * (K : ℝ)) := by
      rw [show c1 * (8 * (K : ℝ) ^ 3 * η ^ 2) =
        (16 * ε ^ 2 * (1 + 4 * ε)) * (η * (K : ℝ)) by rw [hc1_eq]; dsimp [ε]; ring]
      exact mul_le_mul_of_nonneg_right hε_c1G (by positivity)
    have hgrad_coeff : -(η * (K : ℝ) / 2 - η ^ 2 * (K : ℝ) ^ 2 * L) +
        c1 * (8 * (K : ℝ) ^ 3 * η ^ 2) ≤ -(22 / 125 : ℝ) * (η * (K : ℝ)) := by
      have hsub_le : -(η * (K : ℝ) / 2 - η ^ 2 * (K : ℝ) ^ 2 * L) ≤
          -(2 / 5 : ℝ) * (η * (K : ℝ)) := by
        have h1 : η ^ 2 * (K : ℝ) ^ 2 * L = ε * (η * (K : ℝ)) := by dsimp [ε]; ring
        have h2 : ε * (η * (K : ℝ)) ≤ (1 / 10 : ℝ) * (η * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hη (by positivity)
        linarith
      linarith
    have hG_term := mul_le_mul_of_nonneg_right hgrad_coeff
      (expectedGradNormSq_nonneg μ 𝒟 W F η ρ K Q ξ x₀ t)
    have hE_coeff : c1 * (15 * (K : ℝ) * ε ^ 2) +
        (2 * η * (K : ℝ) * L ^ 2 + 8 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) ≤
        4 * (η * (K : ℝ) * L ^ 2) := by
      rw [show c1 * (15 * (K : ℝ) * ε ^ 2) +
          (2 * η * (K : ℝ) * L ^ 2 + 8 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) =
        ((1 + 4 * ε) * (2 + 30 * ε ^ 2)) * (η * (K : ℝ) * L ^ 2) by
          rw [hc1_eq]; dsimp [ε]; ring]
      exact mul_le_mul_of_nonneg_right hε_E (by positivity)
    have hE_term := mul_le_mul_of_nonneg_right hE_coeff (consensusMSE_nonneg μ W F η ρ K Q ξ x₀ t)
    have hrho_direct : (η * (K : ℝ) * L ^ 2 + 4 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) * ρ ^ 2 ≤
        (7 / 5 : ℝ) * (η * (K : ℝ)) * L ^ 2 * ρ ^ 2 := by
      rw [show (η * (K : ℝ) * L ^ 2 + 4 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) * ρ ^ 2 =
        (1 + 4 * ε) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) by dsimp [ε]; ring]
      have h1 := mul_le_mul_of_nonneg_right (show 1 + 4 * ε ≤ 7 / 5 by linarith)
        (show 0 ≤ (η * (K : ℝ)) * L ^ 2 * ρ ^ 2 by positivity)
      linarith
    have hc1K : c1 * (K : ℝ) ≤ (14 / 5 : ℝ) * (η * (K : ℝ) * L ^ 2) := by
      rw [show c1 * (K : ℝ) = (2 + 8 * ε) * (η * (K : ℝ) * L ^ 2) by rw [hc1_eq]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hCloc_term : c1 * ((K : ℝ) * Cloc) ≤ (η * (K : ℝ)) * (
        (28 / 125 : ℝ) * L ^ 2 * ρ ^ 2 +
        9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
      have h1 : c1 * ((K : ℝ) * Cloc) ≤ (14 / 5 : ℝ) * (η * (K : ℝ) * L ^ 2) * Cloc := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc1K hCloc0
      have hrho2 : (14 / 5 : ℝ) * 8 * ε ^ 2 * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) ≤
          (28 / 125 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) :=
        mul_le_mul_of_nonneg_right hε_rho (by positivity)
      have hsigl : (14 / 5 : ℝ) * 3 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2)) ≤
          9 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hsigg : (14 / 5 : ℝ) * 8 *
            ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) ≤
          24 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hexp : (14 / 5 : ℝ) * (η * (K : ℝ) * L ^ 2) * Cloc =
          (14 / 5 : ℝ) * 8 * ε ^ 2 * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) +
          (14 / 5 : ℝ) * 3 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2)) +
          (14 / 5 : ℝ) * 8 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) := by
        dsimp [Cloc, ε]; ring
      have hrhs_eq : (η * (K : ℝ)) * (
            (28 / 125 : ℝ) * L ^ 2 * ρ ^ 2 +
            9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
            24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) =
          (28 / 125 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) +
          9 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2)) +
          24 * ((η * (K : ℝ)) * (η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) := by ring
      linarith
    have hrho_nn : 0 ≤ (η * (K : ℝ)) * L ^ 2 * ρ ^ 2 := by positivity
    have hrho_comb : (7 / 5 : ℝ) * (η * (K : ℝ)) * L ^ 2 * ρ ^ 2 +
        (28 / 125 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) ≤
        (9 / 4 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) := by
      have h1 : (7 / 5 : ℝ) * (η * (K : ℝ)) * L ^ 2 * ρ ^ 2 +
          (28 / 125 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) =
          (203 / 125 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) := by ring
      have h2 := mul_le_mul_of_nonneg_right (show (203 / 125 : ℝ) ≤ 9 / 4 by norm_num) hrho_nn
      linarith
    have hc1_split : c1 * ((K : ℝ) * Cloc +
          15 * (K : ℝ) * ε ^ 2 * consensusMSE μ W F η ρ K Q ξ x₀ t +
          8 * (K : ℝ) ^ 3 * η ^ 2 * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t) =
        c1 * ((K : ℝ) * Cloc) +
        (c1 * (15 * (K : ℝ) * ε ^ 2)) * consensusMSE μ W F η ρ K Q ξ x₀ t +
        (c1 * (8 * (K : ℝ) ^ 3 * η ^ 2)) * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by ring
    have hG_split : -(η * (K : ℝ) / 2 - η ^ 2 * (K : ℝ) ^ 2 * L) *
          expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t +
        (c1 * (8 * (K : ℝ) ^ 3 * η ^ 2)) * expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t =
        (-(η * (K : ℝ) / 2 - η ^ 2 * (K : ℝ) ^ 2 * L) + c1 * (8 * (K : ℝ) ^ 3 * η ^ 2)) *
          expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by ring
    have hE_split : (c1 * (15 * (K : ℝ) * ε ^ 2)) * consensusMSE μ W F η ρ K Q ξ x₀ t +
        (2 * η * (K : ℝ) * L ^ 2 + 8 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3) *
          consensusMSE μ W F η ρ K Q ξ x₀ t =
        (c1 * (15 * (K : ℝ) * ε ^ 2) +
          (2 * η * (K : ℝ) * L ^ 2 + 8 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 3)) *
          consensusMSE μ W F η ρ K Q ξ x₀ t := by ring
    have hrhs_fin : (η * (K : ℝ)) * (
          (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 + 2 * η * L * σ_l ^ 2 +
          9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
          24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) =
        (9 / 4 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) +
        2 * η ^ 2 * (K : ℝ) * L * σ_l ^ 2 +
        (η * (K : ℝ)) * (9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
          24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by ring
    have hCloc_split : (η * (K : ℝ)) * (
          (28 / 125 : ℝ) * L ^ 2 * ρ ^ 2 +
          9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
          24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) =
        (28 / 125 : ℝ) * ((η * (K : ℝ)) * L ^ 2 * ρ ^ 2) +
        (η * (K : ℝ)) * (9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
          24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by ring
    dsimp only [c1] at hc1_mul hc1_split hG_split hE_split hCloc_term
    linarith
  have htel : expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ T -
      expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ 0 =
      ∑ t ∈ Finset.range T,
        (expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ (t + 1) -
          expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t) :=
    (Finset.sum_range_sub (fun t ↦ expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t) T).symm
  have hsum_round := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hround t
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_round
  have hf0 : expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ 0 = globalObj 𝒟 F (avgModel x₀) :=
    expectedGlobalObj_zero ..
  have hfT : fStar ≤ expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ T :=
    expectedGlobalObj_ge_of_isLowerBoundedBy hs hv hlow hξ T
  have hSE_scaled := mul_le_mul_of_nonneg_left hSE_bound
    (show 0 ≤ 4 * (η * (K : ℝ) * L ^ 2) by positivity)
  have hSE_G : 4 * (η * (K : ℝ) * L ^ 2) * (16 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG) ≤
      (1 / 16 : ℝ) * (η * (K : ℝ)) * SG := by
    have heq1 : 4 * (η * (K : ℝ) * L ^ 2) * (16 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG) =
        (64 * (ε ^ 2 * ψ)) * ((η * (K : ℝ)) * SG) := by dsimp [ε]; ring
    have heq2 : (1 / 16 : ℝ) * (η * (K : ℝ)) * SG = (1 / 16 : ℝ) * ((η * (K : ℝ)) * SG) := by
      ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right (show 64 * (ε ^ 2 * ψ) ≤ 1 / 16 by linarith)
      (mul_nonneg (by positivity) hSG0)
  have hSE_C : 4 * (η * (K : ℝ) * L ^ 2) * (2 * (T : ℝ) * ψ * Cloc) =
      (T : ℝ) * (η * (K : ℝ)) * (ψ * (
        64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
        24 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) := by
    dsimp [Cloc]; ring
  have hSG_gap : (1 / 16 : ℝ) * (η * (K : ℝ)) * SG ≤
      ((22 / 125 : ℝ) - (1 / 16 : ℝ)) * ((η * (K : ℝ)) * SG) := by
    rw [show (1 / 16 : ℝ) * (η * (K : ℝ)) * SG = (1 / 16 : ℝ) * ((η * (K : ℝ)) * SG) by ring]
    exact mul_le_mul_of_nonneg_right (show (1 / 16 : ℝ) ≤ 22 / 125 - 1 / 16 by norm_num)
      (mul_nonneg (by positivity) hSG0)
  have hSE_expand : 4 * (η * (K : ℝ) * L ^ 2) *
      (2 * (T : ℝ) * ψ * Cloc + 16 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG) =
      4 * (η * (K : ℝ) * L ^ 2) * (2 * (T : ℝ) * ψ * Cloc) +
      4 * (η * (K : ℝ) * L ^ 2) * (16 * (K : ℝ) ^ 2 * η ^ 2 * ψ * SG) := by ring
  have hSG_split : ((22 / 125 : ℝ) - (1 / 16 : ℝ)) * ((η * (K : ℝ)) * SG) =
      (22 / 125 : ℝ) * (η * (K : ℝ)) * SG - (1 / 16 : ℝ) * (η * (K : ℝ)) * SG := by ring
  have hgoal_eq : (globalObj 𝒟 F (avgModel x₀) - fStar) +
      (T : ℝ) * (η * (K : ℝ)) * (
        (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 + 2 * η * L * σ_l ^ 2 +
        9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 + 24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
        ψ * (64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
             24 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
             64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) =
      (globalObj 𝒟 F (avgModel x₀) - fStar) +
      (T : ℝ) * ((η * (K : ℝ)) * (
        (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 + 2 * η * L * σ_l ^ 2 +
        9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 + 24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) +
      (T : ℝ) * (η * (K : ℝ)) * (ψ * (
        64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
        24 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)) := by ring
  dsimp only [SE, SG, ψ] at hSE_scaled hSE_G hSE_C hSG_gap hSE_expand hSG_split hgoal_eq ⊢
  linarith

/-- Repaired time-averaged non-convex convergence bound for `DFedSAM-MGS` over
`t ∈ Finset.range T`. -/
theorem dfedSAMMGS_convergence_avg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) ≤ 1) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      36 * L ^ 2 * ρ ^ 2 +
      32 * η * L * σ_l ^ 2 +
      144 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      384 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
        (1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden : 0 < η * (K : ℝ) * (T : ℝ) := mul_pos (mul_pos hη0 hKpos) hTpos
  have hsum := sum_expectedGradNormSq_le hm hK hQ hW hx₀ hs hv hlow hξ hρ hη0 hη hη_net T
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hden.le)
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
  have hη_ne : η ≠ 0 := hη0.ne'
  have hlhs : 16 / (η * (K : ℝ) * (T : ℝ)) * ((1 / 16 : ℝ) * (η * (K : ℝ)) *
      ∑ t ∈ Finset.range T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
    field_simp [hη_ne, hK0, hT0]
  have hrhs : 16 / (η * (K : ℝ) * (T : ℝ)) * ((globalObj 𝒟 F (avgModel x₀) - fStar) +
      (T : ℝ) * (η * (K : ℝ)) * (
        (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 + 2 * η * L * σ_l ^ 2 +
        9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 + 24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
        (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
          (64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
           24 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
           64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2))) =
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      36 * L ^ 2 * ρ ^ 2 + 32 * η * L * σ_l ^ 2 +
      144 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 + 384 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
        (1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
    field_simp [hη_ne, hK0, hT0]
    ring
  linarith

/-- Repaired minimum-over-horizon non-convex convergence bound for `DFedSAM-MGS` over
`t ∈ Finset.range T` using the sharp consensus factor `λ^(2Q) / (1 - λ^Q)^2`. -/
theorem dfedSAMMGS_convergence {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) ≤ 1) :
    (Finset.range T).inf' ⟨0, Finset.mem_range.mpr hT⟩
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀) ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      36 * L ^ 2 * ρ ^ 2 +
      32 * η * L * σ_l ^ 2 +
      144 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      384 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
        (1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hinf := inf'_le_inv_card_mul_sum ⟨0, Finset.mem_range.mpr hT⟩
    (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀)
  rw [Finset.card_range] at hinf
  exact hinf.trans (dfedSAMMGS_convergence_avg hm hK hQ hT hW hx₀ hs hv hlow hξ hρ hη0 hη hη_net)

/-- Repaired minimum-over-horizon non-convex convergence bound for `DFedSAM-MGS` over
`t ∈ Finset.range T` expressed in terms of `phiMetric (spectralParam hW) m Q`. -/
theorem dfedSAMMGS_convergence_phiMetric {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) ≤ 1) :
    (Finset.range T).inf' ⟨0, Finset.mem_range.mpr hT⟩
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀) ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      36 * L ^ 2 * ρ ^ 2 +
      32 * η * L * σ_l ^ 2 +
      144 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      384 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      phiMetric (spectralParam hW) m Q *
        (1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hbase := dfedSAMMGS_convergence hm hK hQ hT hW hx₀ hs hv hlow hξ hρ hη0 hη hη_net
  have hphi :=
    pow_two_mul_div_le_phiMetric (spectralParam_nonneg hW) (spectralParam_lt_one hW) m hQ
  have hnn : 0 ≤ 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
      384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hphi hnn]

/-- Repaired non-convex convergence bound for single-gossip `DFedSAM` (`Q = 1`) over
`t ∈ Finset.range T`, bounded using `4 / (1 - spectralParam hW) ^ 2`. -/
theorem dfedSAM_convergence {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ 2 / (1 - spectralParam hW) ^ 2) ≤ 1) :
    (Finset.range T).inf' ⟨0, Finset.mem_range.mpr hT⟩
        (expectedGradNormSq μ 𝒟 W F η ρ K 1 ξ x₀) ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      36 * L ^ 2 * ρ ^ 2 +
      32 * η * L * σ_l ^ 2 +
      144 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      384 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (4 / (1 - spectralParam hW) ^ 2) *
        (1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hnet1 : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * 1) / (1 - spectralParam hW ^ 1) ^ 2) ≤ 1 := by
    simpa using hη_net
  have hbase := dfedSAMMGS_convergence_phiMetric hm hK (Q := 1) le_rfl hT hW hx₀ hs hv hlow hξ
    hρ hη0 hη hnet1
  have hphi := phiMetric_one_le (spectralParam_lt_one hW) m
  have hnn : 0 ≤ 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
      384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hphi hnn]

/-- Repaired minimum-over-`Icc 1 T` non-convex convergence bound for `DFedSAM-MGS` using the
sharp consensus factor `λ^(2Q) / (1 - λ^Q)^2`. -/
theorem dfedSAMMGS_convergence_Icc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) ≤ 1) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀) ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      72 * L ^ 2 * ρ ^ 2 +
      64 * η * L * σ_l ^ 2 +
      288 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      768 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
        (2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         768 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hinf := inf'_le_inv_card_mul_sum (Finset.nonempty_Icc.mpr hT)
    (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀)
  have hcard : (Finset.Icc 1 T).card = T := by simp
  rw [hcard] at hinf
  have hsub : Finset.Icc 1 T ⊆ Finset.range (T + 1) := fun t ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2)
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t ≤
      ∑ t ∈ Finset.range (T + 1), expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ expectedGradNormSq_nonneg ..
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden : 0 < η * (K : ℝ) * (T : ℝ) := mul_pos (mul_pos hη0 hKpos) hTpos
  have hbound := sum_expectedGradNormSq_le hm hK hQ hW hx₀ hs hv hlow hξ hρ hη0 hη hη_net (T + 1)
  have hcomb : (1 / 16 : ℝ) * (η * (K : ℝ)) *
      ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀)) ≤
      (1 / 16 : ℝ) * (η * (K : ℝ)) *
        ∑ t ∈ Finset.range (T + 1), expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
    have h1 : (T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀) ≤
        ∑ t ∈ Finset.Icc 1 T, expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
      have hmul := mul_le_mul_of_nonneg_left hinf hTpos.le
      rwa [mul_inv_cancel_left₀ hTpos.ne'] at hmul
    exact mul_le_mul_of_nonneg_left (h1.trans hsum_le) (by positivity)
  have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  let B : ℝ := (9 / 4 : ℝ) * L ^ 2 * ρ ^ 2 + 2 * η * L * σ_l ^ 2 +
    9 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 + 24 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
    (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
      (64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
       24 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
       64 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2)
  have hL : 0 ≤ L := (isSampleLipschitzSmooth_iff.mp hs).1
  have hB0 : 0 ≤ B := by
    have hψ : 0 ≤ spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2 :=
      div_nonneg (pow_nonneg (spectralParam_nonneg hW) _) (sq_nonneg _)
    dsimp [B]
    positivity
  have hB_le : ((T + 1 : ℕ) : ℝ) * (η * (K : ℝ)) * B ≤ 2 * (T : ℝ) * (η * (K : ℝ)) * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT1 (by positivity)) hB0
  have hbound' : 1 / 16 * (η * (K : ℝ)) *
      ∑ t ∈ Finset.range (T + 1), expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t ≤
      (globalObj 𝒟 F (avgModel x₀) - fStar) + ((T + 1 : ℕ) : ℝ) * (η * (K : ℝ)) * B :=
    hbound
  have hstep2 : 16 / (η * (K : ℝ) * (T : ℝ)) * ((1 / 16 : ℝ) * (η * (K : ℝ)) *
      ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀))) ≤
      16 / (η * (K : ℝ) * (T : ℝ)) * ((globalObj 𝒟 F (avgModel x₀) - fStar) +
        2 * (T : ℝ) * (η * (K : ℝ)) * B) :=
    (mul_le_mul_of_nonneg_left (hcomb.trans hbound')
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hden.le)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
  have hη_ne : η ≠ 0 := hη0.ne'
  have hlhs : 16 / (η * (K : ℝ) * (T : ℝ)) * ((1 / 16 : ℝ) * (η * (K : ℝ)) *
      ((T : ℝ) * (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀))) =
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀) := by
    field_simp [hη_ne, hK0, hT0]
  have hrhs : 16 / (η * (K : ℝ) * (T : ℝ)) *
      ((globalObj 𝒟 F (avgModel x₀) - fStar) + 2 * (T : ℝ) * (η * (K : ℝ)) * B) =
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      72 * L ^ 2 * ρ ^ 2 + 64 * η * L * σ_l ^ 2 +
      288 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 + 768 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) *
        (2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         768 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
    dsimp [B]
    field_simp [hη_ne, hK0, hT0]
    ring
  linarith

/-- Repaired minimum-over-`Icc 1 T` non-convex convergence bound for `DFedSAM-MGS` expressed in
terms of `phiMetric (spectralParam hW) m Q`. -/
theorem dfedSAMMGS_convergence_Icc_phiMetric {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K Q T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * Q) / (1 - spectralParam hW ^ Q) ^ 2) ≤ 1) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀) ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      72 * L ^ 2 * ρ ^ 2 +
      64 * η * L * σ_l ^ 2 +
      288 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      768 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      phiMetric (spectralParam hW) m Q *
        (2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         768 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hbase := dfedSAMMGS_convergence_Icc hm hK hQ hT hW hx₀ hs hv hlow hξ hρ hη0 hη hη_net
  have hphi :=
    pow_two_mul_div_le_phiMetric (spectralParam_nonneg hW) (spectralParam_lt_one hW) m hQ
  have hnn : 0 ≤ 2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
      768 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hphi hnn]

/-- Repaired minimum-over-`Icc 1 T` non-convex convergence bound for single-gossip `DFedSAM`
(`Q = 1`), bounded using `4 / (1 - spectralParam hW) ^ 2`. -/
theorem dfedSAM_convergence_Icc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ_l σ_g η ρ fStar : ℝ} {K T : ℕ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ} {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hW : IsGossipMatrix G W) (hx₀ : IsConsensusInit x₀)
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hlow : IsLowerBoundedBy (globalObj 𝒟 F) fStar)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (hρ : 0 ≤ ρ) (hη0 : 0 < η)
    (hη : η * (K : ℝ) * L ≤ 1 / 10)
    (hη_net : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ 2 / (1 - spectralParam hW) ^ 2) ≤ 1) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (expectedGradNormSq μ 𝒟 W F η ρ K 1 ξ x₀) ≤
      16 * (globalObj 𝒟 F (avgModel x₀) - fStar) / (η * (K : ℝ) * (T : ℝ)) +
      72 * L ^ 2 * ρ ^ 2 +
      64 * η * L * σ_l ^ 2 +
      288 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      768 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
      (4 / (1 - spectralParam hW) ^ 2) *
        (2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
         768 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
         2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) := by
  have hnet1 : 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
      (spectralParam hW ^ (2 * 1) / (1 - spectralParam hW ^ 1) ^ 2) ≤ 1 := by
    simpa using hη_net
  have hbase := dfedSAMMGS_convergence_Icc_phiMetric hm hK (Q := 1) le_rfl hT hW hx₀ hs hv hlow hξ
    hρ hη0 hη hnet1
  have hphi := phiMetric_one_le (spectralParam_lt_one hW) m
  have hnn : 0 ≤ 2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
      768 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
      2048 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hphi hnn]

end ConvergenceBounds

end Papers.arxiv_2302_04083
