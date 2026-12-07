module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v5),
   https://arxiv.org/abs/2306.15865v5, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2306_15865.MVUE

/-!
# Network DP MVUE, Repeated-Noise Divergence, Smooth Sensitivity, and Errata

This module formalizes Corollary 3.2, joint Signal DP post-processing immunity, repeated-noise
MVUE divergence, Nissim--Raskhodnikova--Smith (2007) smooth-sensitivity $(\varepsilon,
\delta)$-indistinguishability, and the Section A.2, complete-graph tightness, and log-normal
smooth-sensitivity errata from Marios Papachristou and M. Amin Rahimian, *Differentially Private
Distributed Estimation and Learning* (`arXiv:2306.15865v5`).

## Main declarations

- `Papers.arxiv_2306_15865.mvue_networkDP_totalError_laplace`: Corollary 3.2 Total Error bounds
  for Network DP Laplace noise.
- `Papers.arxiv_2306_15865.mvue_joint_postprocessing_signalDP`: round-independent joint
  $\varepsilon$-Signal DP post-processing immunity.
- `Papers.arxiv_2306_15865.repeatedNoiseMVUE`,
  `Papers.arxiv_2306_15865.repeatedNoiseMVUE_eq_sum`,
  `Papers.arxiv_2306_15865.repeatedNoiseMVUE_consensus_mse_ge`,
  `Papers.arxiv_2306_15865.repeatedNoiseMVUE_tendsto_atTop`: repeated-noise MVUE dynamics and
  MSE divergence to $+\infty$.
- `Papers.arxiv_2306_15865.laplace_smoothSensitivity_approxIndistinguishable`,
  `Papers.arxiv_2306_15865.laplace_smoothSensitivity_approxIndistinguishable_explicit`:
  Nissim--Raskhodnikova--Smith smooth-sensitivity $(\varepsilon, \delta)$-DP guarantee.
- `Papers.arxiv_2306_15865.erratum_secA2_network_dp_t1_fails`,
  `Papers.arxiv_2306_15865.erratum_secA2_network_dp_t2_fails`,
  `Papers.arxiv_2306_15865.erratum_secA2_marginal_inversion_false`,
  `Papers.arxiv_2306_15865.erratum_mvue_tightness_complete_graph`,
  `Papers.arxiv_2306_15865.not_bddAbove_smoothSensitivity_log`: counterexamples for Section A.2,
  $K_n$ tightness, and unbounded exact log-normal smooth sensitivity.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v5`):

- Section `\label{sec:MVUE}` (lines 436--457): Corollary
  `\label{corollary:cop_min_var_unbiased_estimation_network}`, eq. (9)
  (`\label{eq:smooth_sensitivity_log_normal}`, line 443), repeated-noise remark, and tightness
  remark.
- Appendix `\label{app:proofs}`, Subsections
  `\label{proof:theorem:cop_min_var_unbiased_estimation_signal}`
  (`\label{supp:eq:mvue_total_bound}`, line 730) and
  `\label{proof:corollary:cop_min_var_unbiased_estimation_network}` (lines 738--760; unnumbered
  display at line 755).

## Formalization Notes

- Exact smooth sensitivity eq. (9) (`\label{eq:smooth_sensitivity_log_normal}`, line 443) for
  $\log s$ over $s' > 0$ is unbounded above (`not_bddAbove_smoothSensitivity_log`); linearized
  $1/(e\gamma s)$ holds in `Defs.lean`.
- Section A.2 fails at $t = 1$ for $\varepsilon < 3$ (`erratum_secA2_network_dp_t1_fails`), at
  $t \ge 2$ for all $\varepsilon$ (`erratum_secA2_network_dp_t2_fails`), and in the unnumbered
  display at line 755 (`erratum_secA2_marginal_inversion_false`); repaired by joint post-processing
  (`mvue_joint_postprocessing_signalDP`).
- Complete-graph tightness (line 455; `\label{supp:eq:mvue_total_bound}`, line 730): exact
  $\mathrm{TE} \le \sqrt{2}/\varepsilon$ whereas the bound scales as $\sqrt{2n}/\varepsilon$
  (`erratum_mvue_tightness_complete_graph`).
-/

public section

namespace Papers.arxiv_2306_15865

open Filter MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped ENNReal InnerProductSpace

/-! ### 1. Corollary 3.2 and Joint Signal DP Post-Processing -/

/-- Corollary 3.2 Total Error bounds for Network DP Laplace noise
$d_j \sim \mathrm{Lap}\bigl(0, \max\{\max_{k \in \mathcal{N}_j} a_{jk}, \Delta\} /
\varepsilon\bigr)$ bounded in terms of $a = \max_{i \neq j} a_{ij}$. -/
theorem mvue_networkDP_totalError_laplace {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S)
    {Δ ε : ℝ} (hε : 0 < ε) (hb_pos : ∀ j : Fin n, 0 < max (maxNeighborWeight G A j) Δ)
    {d : Fin n → Ω → ℝ}
    (hd_law : ∀ j : Fin n, HasLaw (d j) (TauCeti.Probability.laplaceMeasure 0
      (max (maxNeighborWeight G A j) Δ / ε)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE ξ s) ≤
        Real.sqrt 2 * (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) *
            (max (maxOffDiag A) Δ / ε) +
          Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat ξ s ∧
      expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE ξ s) ≤
        2 * (n : ℝ) * spectralBeta A hA ^ t * (maxAbsStat ξ s + max (maxOffDiag A) Δ / ε) +
          2 * (max (maxOffDiag A) Δ / ε) := by
  have hle : ∀ j : Fin n, max (maxNeighborWeight G A j) Δ / ε ≤ max (maxOffDiag A) Δ / ε :=
    fun j ↦ div_le_div_of_nonneg_right (max_le_max_right Δ (maxNeighborWeight_le_maxOffDiag G j
      fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hDS)) hε.le
  have hB : 0 < max (maxOffDiag A) Δ / ε :=
    lt_of_lt_of_le (div_pos (hb_pos ⟨0, NeZero.pos n⟩) hε) (hle ⟨0, NeZero.pos n⟩)
  have hsharp := mvue_laplace_totalError_helper hA hDS ξ s hB
    (fun j ↦ div_pos (hb_pos j) hε) hle hd_law huncorr t
  exact ⟨hsharp, hsharp.trans (te_sharp_le_linear _ (maxAbsStat ξ s) _
    (pow_nonneg (spectralBeta_nonneg A hA) t) (maxAbsStat_nonneg ξ s) hB.le)⟩

/-- Round-independent joint $\varepsilon$-Signal DP post-processing immunity for `privateMVUE`. -/
theorem mvue_joint_postprocessing_signalDP {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ → ℝ)
    {Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε)
    {d : Fin n → Ω → ℝ} (hd_indep : iIndepFun d P)
    (hd_law : ∀ j : Fin n, HasLaw (d j) (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) P)
    {s s' : Fin n → ℝ} (hs : ∑ i : Fin n, |s i - s' i| ≤ 1) (t : ℕ) :
    InformationTheory.IsApproxIndistinguishable ε 0
      (P.map fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
      (P.map fun ω ↦ privateMVUE A ξ s' (fun j ↦ d j ω) t) := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hpi : P.map (fun ω j ↦ d j ω) = InformationTheory.laplacePiMeasure 0 (Δ / ε) :=
    (hd_indep.hasLaw_pi hd_law).map_eq
  have hm_pow : Measurable (fun v : Fin n → ℝ ↦ (A ^ t) *ᵥ v) :=
    measurable_pi_iff.mpr fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hmap_eq : ∀ u : Fin n → ℝ, (P.map fun ω ↦ privateMVUE A ξ u (fun j ↦ d j ω) t) =
      (InformationTheory.laplacePiMeasure (statVec ξ u) (Δ / ε)).map
        (fun v : Fin n → ℝ ↦ (A ^ t) *ᵥ v) := fun u ↦ by
    have hm_add : Measurable (fun v : Fin n → ℝ ↦ v + statVec ξ u) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).add_const _
    have hm_d := aemeasurable_pi_iff.mpr fun j ↦ (hd_law j).aemeasurable
    rw [show (fun ω ↦ privateMVUE A ξ u (fun j ↦ d j ω) t) = (fun v : Fin n → ℝ ↦ (A ^ t) *ᵥ v) ∘
          ((fun v ↦ v + statVec ξ u) ∘ (fun ω (j : Fin n) ↦ d j ω)) from
        funext fun ω ↦ funext fun i ↦ by simp [privateMVUE_eq_pow_mulVec, add_comm],
      ← AEMeasurable.map_map_of_aemeasurable hm_pow.aemeasurable (hm_add.comp_aemeasurable hm_d),
      ← AEMeasurable.map_map_of_aemeasurable hm_add.aemeasurable hm_d, hpi,
      InformationTheory.laplacePiMeasure_map_add_const, zero_add]
  rw [hmap_eq s, hmap_eq s']
  have hbound : (∑ i : Fin n, |statVec ξ s i - statVec ξ s' i|) / (Δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc ∑ i : Fin n, |statVec ξ s i - statVec ξ s' i|
        ≤ ∑ i : Fin n, Δ * |s i - s' i| := by
          simp only [statVec_apply]
          exact Finset.sum_le_sum fun i _ ↦ (hasGlobalSensitivity_iff.mp hξ).2 (s i) (s' i)
      _ = Δ * ∑ i : Fin n, |s i - s' i| := (Finset.mul_sum _ _ _).symm
      _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hs hΔ.le
      _ = ε * (Δ / ε) := by field_simp [hε.ne']
  exact ((InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb
    (statVec ξ s) (statVec ξ s')).mono hbound le_rfl).map hm_pow

/-! ### 2. Repeated-Noise MVUE Divergence (`sec:MVUE` Remark) -/

/-- Repeated-noise distributed MVUE dynamics: $\bar{\nu}_0 = \xi(s) + d_0$ and
$\bar{\nu}_{t+1} = A \bar{\nu}_t + d_{t+1}$. -/
def repeatedNoiseMVUE {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ : S → ℝ)
    (s : Fin n → S) (d : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => statVec ξ s + d 0
  | t + 1 => A *ᵥ repeatedNoiseMVUE A ξ s d t + d (t + 1)

@[simp] lemma repeatedNoiseMVUE_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : ℕ → Fin n → ℝ) :
    repeatedNoiseMVUE A ξ s d 0 = statVec ξ s + d 0 := by rfl

@[simp] lemma repeatedNoiseMVUE_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : ℕ → Fin n → ℝ) (t : ℕ) :
    repeatedNoiseMVUE A ξ s d (t + 1) = A *ᵥ repeatedNoiseMVUE A ξ s d t + d (t + 1) := by rfl

/-- Closed-form unrolling $\bar{\nu}_t = A^t \xi(s) + \sum_{\tau=0}^t A^\tau d_{t-\tau}$. -/
theorem repeatedNoiseMVUE_eq_sum {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : ℕ → Fin n → ℝ) (t : ℕ) :
    repeatedNoiseMVUE A ξ s d t =
      (A ^ t) *ᵥ statVec ξ s + ∑ τ ∈ Finset.range (t + 1), (A ^ τ) *ᵥ d (t - τ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [repeatedNoiseMVUE_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Matrix.mulVec_sum, add_assoc,
      Finset.sum_range_succ' (fun τ ↦ (A ^ τ) *ᵥ d (t + 1 - τ)) (t + 1)]
    congr 1; simp only [pow_zero, one_mulVec, Nat.sub_zero]; congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.succ_sub_succ_eq_sub]

private lemma sum_pow_mulVec_of_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (τ : ℕ) (u : Fin n → ℝ) :
    ∑ i : Fin n, ((A ^ τ) *ᵥ u) i = ∑ j : Fin n, u j := by
  have hpow : A ^ τ ∈ doublyStochastic ℝ (Fin n) := (doublyStochastic ℝ (Fin n)).pow_mem hDS τ
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hpow j, one_mul]

/-- Lower bound on MSE for repeated-noise MVUE along the consensus mode. -/
theorem repeatedNoiseMVUE_consensus_mse_ge {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ)
    (s : Fin n → S) {d : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r : ℕ, ∀ j : Fin n, MemLp (d r j) 2 P)
    (hmean : ∀ r : ℕ, ∀ j : Fin n, ∫ ω, d r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    {σSq : ℝ} (hvar : ∀ r : ℕ, ∀ j : Fin n, σSq ≤ variance (d r j) P) (t : ℕ) :
    (t + 1 : ℝ) * σSq ≤
      ∫ ω, ‖toEuclid (repeatedNoiseMVUE A ξ s (fun r j ↦ d r j ω) t) -
        consensusVec n (centralizedMVUE ξ s)‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let v : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    toEuclid (repeatedNoiseMVUE A ξ s (fun r j ↦ d r j ω) t) -
      consensusVec n (centralizedMVUE ξ s)
  let X : Fin (t + 1) × Fin n → Ω → ℝ := fun p ω ↦ d (t - p.1.val) p.2 ω
  have hv_coord : ∀ ω i, (v ω) i = (((A ^ t) *ᵥ statVec ξ s) i - centralizedMVUE ξ s) +
      ∑ c ∈ Finset.range (t + 1), ((A ^ c) *ᵥ (fun j ↦ d (t - c) j ω)) i := fun ω i ↦ by
    change (toEuclid (repeatedNoiseMVUE A ξ s (fun r j ↦ d r j ω) t) -
      consensusVec n (centralizedMVUE ξ s)) i = _
    rw [consensusVec_eq_toEuclid, ← toEuclid_sub, toEuclid_apply, Pi.sub_apply,
      repeatedNoiseMVUE_eq_sum]
    simp [Finset.sum_apply]; ring
  have hu_eq : ∀ ω, ⟪unitConsensusVec n, v ω⟫_ℝ ^ 2 =
      (n : ℝ)⁻¹ * (∑ p : Fin (t + 1) × Fin n, X p ω) ^ 2 := fun ω ↦ by
    have hv_sum : ∑ i : Fin n, (v ω) i = ∑ p : Fin (t + 1) × Fin n, X p ω := by
      simp_rw [hv_coord ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_pow_mulVec_of_mem_doublyStochastic hDS t (statVec ξ s),
        sum_statVec_eq_mul_centralizedMVUE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_self, zero_add]
      rw [Finset.sum_comm]; simp_rw [sum_pow_mulVec_of_mem_doublyStochastic hDS, X]
      rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun c ↦ ∑ y : Fin n, d (t - c) y ω)]
    rw [inner_unitConsensusVec, hv_sum, mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
  have hX_L2 : ∀ p, MemLp (X p) 2 P := fun p ↦ hL2 (t - p.1.val) p.2
  have hX_uncorr : Pairwise fun p q : Fin (t + 1) × Fin n ↦ cov[X p, X q; P] = 0 := fun p q hpq ↦
    huncorr (i := (t - p.1.val, p.2)) (j := (t - q.1.val, q.2)) fun heq ↦ hpq <| by
      simp only [Prod.mk.injEq] at heq
      have hp1 : p.1.val ≤ t := Nat.lt_succ_iff.mp p.1.isLt
      have hq1 : q.1.val ≤ t := Nat.lt_succ_iff.mp q.1.isLt
      exact Prod.ext (Fin.ext (by omega)) heq.2
  have hint_v : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := by
    have hcoord_L2 : ∀ i : Fin n, MemLp (fun ω ↦ (v ω) i) 2 P := fun i ↦ by
      rw [show (fun ω ↦ (v ω) i) = fun ω ↦ (((A ^ t) *ᵥ statVec ξ s) i - centralizedMVUE ξ s) +
            ∑ p : Fin (t + 1) × Fin n, (A ^ p.1.val) i p.2 * X p ω from funext fun ω ↦ by
          rw [hv_coord ω i]; simp only [Matrix.mulVec, dotProduct]
          rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
            (fun c ↦ ∑ y : Fin n, (A ^ c) i y * d (t - c) y ω) (t + 1)]]
      exact (memLp_const _).add
        (memLp_finsetSum Finset.univ fun p _ ↦ (hX_L2 p).const_mul ((A ^ p.1.val) i p.2))
    rw [show (fun ω ↦ ‖v ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, (v ω i) ^ 2 from funext fun ω ↦ by
      dsimp [v]; rw [consensusVec_eq_toEuclid, ← toEuclid_sub, norm_toEuclid_sq]
      simp [toEuclid_apply]]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq (hcoord_L2 i).aestronglyMeasurable).mp (hcoord_L2 i)
  have hint_u : Integrable (fun ω ↦ ⟪unitConsensusVec n, v ω⟫_ℝ ^ 2) P := by
    simpa [hu_eq] using (integrable_sq_sum_of_memLp hX_L2).const_mul (n : ℝ)⁻¹
  have hint_le := integral_mono hint_u hint_v fun ω ↦ by
    linarith [norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq (v ω),
      sq_nonneg ‖perpConsensus (v ω)‖]
  have hIu : ∫ ω, ⟪unitConsensusVec n, v ω⟫_ℝ ^ 2 ∂P =
      (n : ℝ)⁻¹ * ∑ p : Fin (t + 1) × Fin n, variance (X p) P := by
    simp_rw [hu_eq]; rw [integral_const_mul,
      integral_sq_sum_eq_sum_variance hX_L2 (fun p ↦ hmean (t - p.1.val) p.2) hX_uncorr]
  have hdiv : (t + 1 : ℝ) * σSq ≤ (n : ℝ)⁻¹ * ∑ p : Fin (t + 1) × Fin n, variance (X p) P := by
    have hsum : ((t + 1 : ℝ) * (n : ℝ)) * σSq ≤ ∑ p : Fin (t + 1) × Fin n, variance (X p) P :=
      (show ((t + 1 : ℝ) * (n : ℝ)) * σSq = ∑ _p : Fin (t + 1) × Fin n, σSq by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]) ▸
        Finset.sum_le_sum fun p _ ↦ hvar (t - p.1.val) p.2
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq'
      (by field_simp [hn_pos.ne'])
  exact hdiv.trans (hIu ▸ hint_le)

/-- Divergence to $+\infty$ of the repeated-noise MVUE MSE as $t \to \infty$. -/
theorem repeatedNoiseMVUE_tendsto_atTop {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ)
    (s : Fin n → S) {d : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r : ℕ, ∀ j : Fin n, MemLp (d r j) 2 P)
    (hmean : ∀ r : ℕ, ∀ j : Fin n, ∫ ω, d r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    {σSq : ℝ} (hσ : 0 < σSq) (hvar : ∀ r : ℕ, ∀ j : Fin n, σSq ≤ variance (d r j) P) :
    Tendsto (fun t : ℕ ↦
        ∫ ω, ‖toEuclid (repeatedNoiseMVUE A ξ s (fun r j ↦ d r j ω) t) -
          consensusVec n (centralizedMVUE ξ s)‖ ^ 2 ∂P) atTop atTop :=
  tendsto_atTop_mono (repeatedNoiseMVUE_consensus_mse_ge hDS ξ s hL2 hmean huncorr hvar)
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
      hσ)

/-! ### 3. NRS Smooth-Sensitivity $(\varepsilon, \delta)$-DP Guarantee (`sec:MVUE` Remark) -/

private lemma measureReal_laplaceMeasure_abs_sub_ge {b : ℝ} (hb : 0 < b) (a r : ℝ)
    (hr : 0 ≤ r) :
    (TauCeti.Probability.laplaceMeasure a b).real {y : ℝ | r ≤ |y - a|} =
      Real.exp (-b⁻¹ * r) := by
  have hs : MeasurableSet {y : ℝ | r ≤ |y - a|} :=
    measurableSet_Ici.preimage (continuous_id.sub continuous_const).abs.measurable
  have hmap : (TauCeti.Probability.laplaceMeasure 0 b).map (· + a) =
      TauCeti.Probability.laplaceMeasure a b := by
    rw [TauCeti.Probability.laplaceMeasure_map_add_const 0 a b, zero_add]
  rw [← hmap, map_measureReal_apply (measurable_id'.add_const a) hs,
    show (fun x : ℝ ↦ x + a) ⁻¹' {y : ℝ | r ≤ |y - a|} = {x : ℝ | r ≤ |x|} by ext x; simp,
    InformationTheory.measureReal_abs_ge_laplaceMeasure hb hr]

private lemma laplace_smoothSensitivity_pdf_le {a₁ a₂ b₁ b₂ S₀ γ ε L : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hγ : 0 < γ) (hSens : |a₁ - a₂| ≤ S₀)
    (hb_ratio : b₂ ≤ Real.exp γ * b₁) (hb_inv : b₁ ≤ Real.exp γ * b₂)
    (hSb : S₀ / b₂ ≤ Real.exp γ * (ε / 2))
    (hcal : γ + Real.exp γ * (ε / 2) + (Real.exp γ - 1) * L ≤ ε)
    {y : ℝ} (hy : |y - a₁| ≤ b₁ * L) :
    TauCeti.Probability.laplacePDFReal a₁ b₁ y ≤
      Real.exp ε * TauCeti.Probability.laplacePDFReal a₂ b₂ y := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb₁,
    TauCeti.Probability.laplacePDFReal_of_pos hb₂]
  have hratio : (2 * b₁)⁻¹ ≤ Real.exp γ * (2 * b₂)⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hexp_diff : -|y - a₁| / b₁ ≤
      Real.exp γ * (ε / 2) + (Real.exp γ - 1) * L + (-|y - a₂| / b₂) := by
    have h1b : 1 / b₂ - 1 / b₁ ≤ (Real.exp γ - 1) / b₁ := by
      rw [sub_div]; linarith [(div_le_div_iff₀ hb₂ hb₁ (a := (1 : ℝ)) (c := Real.exp γ)).mpr
        (by linarith)]
    have htri : |y - a₂| / b₂ ≤ |y - a₁| / b₂ + S₀ / b₂ :=
      (div_le_div_of_nonneg_right (by linarith [abs_sub_le y a₁ a₂]) hb₂.le).trans_eq
        (add_div _ _ _)
    have hterm : |y - a₁| / b₂ - |y - a₁| / b₁ ≤ (Real.exp γ - 1) * L := by
      rw [show |y - a₁| / b₂ - |y - a₁| / b₁ = |y - a₁| * (1 / b₂ - 1 / b₁) by ring]
      exact (mul_le_mul_of_nonneg_left h1b (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hy
          (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hγ.le)) hb₁.le)).trans_eq
          (by field_simp [hb₁.ne']))
    rw [neg_div, neg_div]; linarith
  calc (2 * b₁)⁻¹ * Real.exp (-|y - a₁| / b₁)
      ≤ (Real.exp γ * (2 * b₂)⁻¹) *
          Real.exp (Real.exp γ * (ε / 2) + (Real.exp γ - 1) * L + (-|y - a₂| / b₂)) :=
        mul_le_mul hratio (Real.exp_le_exp.mpr hexp_diff) (Real.exp_nonneg _) (by positivity)
    _ = Real.exp (γ + Real.exp γ * (ε / 2) + (Real.exp γ - 1) * L) *
          ((2 * b₂)⁻¹ * Real.exp (-|y - a₂| / b₂)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp ε * ((2 * b₂)⁻¹ * Real.exp (-|y - a₂| / b₂)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcal) (by positivity)

private lemma laplace_smoothSensitivity_one_sided {a₁ a₂ b₁ b₂ ε δ : ℝ} (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hpdf : ∀ y : ℝ, |y - a₁| ≤ b₁ * Real.log (2 / δ) →
      TauCeti.Probability.laplacePDFReal a₁ b₁ y ≤
        Real.exp ε * TauCeti.Probability.laplacePDFReal a₂ b₂ y)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (TauCeti.Probability.laplaceMeasure a₁ b₁).real E ≤
      Real.exp ε * (TauCeti.Probability.laplaceMeasure a₂ b₂).real E + δ := by
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb₁ a₁
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb₂ a₂
  set L : ℝ := Real.log (2 / δ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ₀).mpr (by linarith))
  set G : Set ℝ := {y : ℝ | |y - a₁| ≤ b₁ * L}
  have hG : MeasurableSet G :=
    measurableSet_Iic.preimage (continuous_id.sub continuous_const).abs.measurable
  have hsplit := measureReal_inter_add_sdiff (μ := TauCeti.Probability.laplaceMeasure a₁ b₁)
    (s := E) hG
  have hgood : (TauCeti.Probability.laplaceMeasure a₁ b₁).real (E ∩ G) ≤
      Real.exp ε * (TauCeti.Probability.laplaceMeasure a₂ b₂).real E := by
    have hgm : TauCeti.Probability.laplaceMeasure a₁ b₁ (E ∩ G) ≤
        ENNReal.ofReal (Real.exp ε) * TauCeti.Probability.laplaceMeasure a₂ b₂ (E ∩ G) := by
      rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
        TauCeti.Probability.laplaceMeasure_eq_withDensity, withDensity_apply _ (hE.inter hG),
        withDensity_apply _ (hE.inter hG), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (hE.inter hG) fun y hy ↦ ?_
      rw [TauCeti.Probability.laplacePDF_eq_ofReal, TauCeti.Probability.laplacePDF_eq_ofReal,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hpdf y hy.2)
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      hgm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left)
      (Real.exp_nonneg _))
  have hbad : (TauCeti.Probability.laplaceMeasure a₁ b₁).real (E \ G) ≤ δ := by
    have hm1 := measureReal_mono (μ := TauCeti.Probability.laplaceMeasure a₁ b₁)
      (show E \ G ⊆ {y : ℝ | b₁ * L ≤ |y - a₁|} from
        fun y hy ↦ (not_le.mp (show ¬ |y - a₁| ≤ b₁ * L from hy.2)).le)
    rw [measureReal_laplaceMeasure_abs_sub_ge hb₁ a₁ (b₁ * L) (mul_pos hb₁ hL).le] at hm1
    have hexp_eq : Real.exp (-b₁⁻¹ * (b₁ * L)) = δ / 2 := by
      rw [show -b₁⁻¹ * (b₁ * L) = -Real.log (2 / δ) by dsimp [L]; field_simp [hb₁.ne'],
        Real.exp_neg, Real.exp_log (div_pos two_pos hδ₀), inv_div]
    linarith
  linarith

/-- Nissim--Raskhodnikova--Smith (2007, Corollary 2.4) smooth-sensitivity
$(\varepsilon, \delta)$-DP Laplace guarantee. -/
theorem laplace_smoothSensitivity_approxIndistinguishable (S ξ : ℝ → ℝ)
    (hS_pos : ∀ x : ℝ, 0 < S x) {γ ε δ : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ)
    (hξ : ∀ a b : ℝ, |a - b| ≤ 1 → |ξ a - ξ b| ≤ S a)
    (hS_lo : ∀ a b : ℝ, |a - b| ≤ 1 → Real.exp (-γ) * S a ≤ S b)
    (hS_hi : ∀ a b : ℝ, |a - b| ≤ 1 → S b ≤ Real.exp γ * S a)
    (hcal : γ + Real.exp γ * (ε / 2) + (Real.exp γ - 1) * Real.log (2 / δ) ≤ ε)
    {s s' : ℝ} (hss' : |s - s'| ≤ 1) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (TauCeti.Probability.laplaceMeasure (ξ s) (2 * S s / ε))
      (TauCeti.Probability.laplaceMeasure (ξ s') (2 * S s' / ε)) := by
  set b := 2 * S s / ε; set b' := 2 * S s' / ε
  have hb : 0 < b := div_pos (mul_pos two_pos (hS_pos s)) hε
  have hb' : 0 < b' := div_pos (mul_pos two_pos (hS_pos s')) hε
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (ξ s)
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb' (ξ s')
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE; rw [InformationTheory.approxIndistinguishableReal_iff]
  by_cases hδ₁ : 1 ≤ δ
  · have h1 := measureReal_le_one (μ := TauCeti.Probability.laplaceMeasure (ξ s) b) (s := E)
    have h2 := measureReal_le_one (μ := TauCeti.Probability.laplaceMeasure (ξ s') b') (s := E)
    have hn1 := measureReal_nonneg (μ := TauCeti.Probability.laplaceMeasure (ξ s') b') (s := E)
    have hn2 := measureReal_nonneg (μ := TauCeti.Probability.laplaceMeasure (ξ s) b) (s := E)
    exact ⟨by nlinarith [Real.exp_nonneg ε], by nlinarith [Real.exp_nonneg ε]⟩
  · have hδ_lt : δ < 1 := lt_of_not_ge hδ₁
    have hS2 : S s ≤ Real.exp γ * S s' := by
      have hexp := mul_le_mul_of_nonneg_left (hS_lo s s' hss') (Real.exp_pos γ).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hexp
    have hb12 : b' ≤ Real.exp γ * b :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hS_hi s s' hss') two_pos.le)
        hε.le).trans_eq (by dsimp [b]; ring)
    have hb21 : b ≤ Real.exp γ * b' :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 two_pos.le) hε.le).trans_eq
        (by dsimp [b']; ring)
    have hSb' : S s / b' ≤ Real.exp γ * (ε / 2) := by
      rw [show S s / b' = (ε / 2) * (S s / S s') by
        dsimp [b']; field_simp [hε.ne', (hS_pos s').ne'], mul_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hS_pos s')).mpr hS2) (by positivity)
    have hSb : S s / b ≤ Real.exp γ * (ε / 2) := by
      rw [show S s / b = 1 * (ε / 2) by dsimp [b]; field_simp [hε.ne', (hS_pos s).ne']]
      exact mul_le_mul_of_nonneg_right (Real.one_le_exp hγ.le) (by positivity)
    exact ⟨laplace_smoothSensitivity_one_sided hb hb' hδ hδ_lt
        (fun y hy ↦ laplace_smoothSensitivity_pdf_le hb hb' hγ (hξ s s' hss')
          hb12 hb21 hSb' hcal hy) hE,
      laplace_smoothSensitivity_one_sided hb' hb hδ hδ_lt
        (fun y hy ↦ laplace_smoothSensitivity_pdf_le hb' hb hγ
          (by simpa [abs_sub_comm] using hξ s s' hss') hb21 hb12 hSb hcal hy) hE⟩

/-- Explicit parameter specialization of `laplace_smoothSensitivity_approxIndistinguishable` for
$0 < \varepsilon \le 1$, $0 < \delta \le 1$, and
$\gamma = \varepsilon / (8 (1 + \ln(2 / \delta)))$. -/
theorem laplace_smoothSensitivity_approxIndistinguishable_explicit (S ξ : ℝ → ℝ)
    (hS_pos : ∀ x : ℝ, 0 < S x) {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hξ : ∀ a b : ℝ, |a - b| ≤ 1 → |ξ a - ξ b| ≤ S a)
    (hS_lo : ∀ a b : ℝ, |a - b| ≤ 1 →
      Real.exp (-(ε / (8 * (1 + Real.log (2 / δ))))) * S a ≤ S b)
    (hS_hi : ∀ a b : ℝ, |a - b| ≤ 1 →
      S b ≤ Real.exp (ε / (8 * (1 + Real.log (2 / δ)))) * S a)
    {s s' : ℝ} (hss' : |s - s'| ≤ 1) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (TauCeti.Probability.laplaceMeasure (ξ s) (2 * S s / ε))
      (TauCeti.Probability.laplaceMeasure (ξ s') (2 * S s' / ε)) := by
  set L : ℝ := Real.log (2 / δ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  set γ : ℝ := ε / (8 * (1 + L))
  have hγ_pos : 0 < γ := div_pos hε (by positivity)
  have hden : (8 : ℝ) ≤ 8 * (1 + L) := by linarith
  have hγ_le_half : γ ≤ 1 / 2 :=
    (div_le_div₀ zero_le_one hε₁ (by norm_num) hden).trans (by norm_num)
  have hexp_bound : Real.exp γ ≤ 1 + 2 * γ := by
    have hsub : 0 < 1 - γ := by linarith
    refine (inv_le_inv₀ (Real.exp_pos (-γ)) hsub |>.mpr
        (by linarith [Real.add_one_le_exp (-γ)])).trans' ?_ |>.trans ?_
    · rw [Real.exp_neg, inv_inv]
    · rw [inv_eq_one_div, div_le_iff₀ hsub]; nlinarith [hγ_pos.le, hγ_le_half]
  have hγL : 2 * γ * L ≤ ε / 4 :=
    (show 2 * γ * L = ε / 4 * (L / (1 + L)) by dsimp [γ]; field_simp; ring) ▸
      (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
  have hcal : γ + Real.exp γ * (ε / 2) + (Real.exp γ - 1) * L ≤ ε := by
    have hγ_le8 : γ ≤ ε / 8 := div_le_div_of_nonneg_left hε.le (by norm_num) hden
    have h2 := mul_le_mul_of_nonneg_right hexp_bound (by positivity : 0 ≤ ε / 2)
    have h3 := mul_le_mul_of_nonneg_right (by linarith : Real.exp γ - 1 ≤ 2 * γ) hL.le
    have hγε : γ * ε ≤ ε / 8 := by nlinarith
    nlinarith
  exact laplace_smoothSensitivity_approxIndistinguishable S ξ hS_pos hγ_pos hε hδ hξ hS_lo hS_hi
    hcal hss'

/-! ### 4. Section A.2 Errata, Complete-Graph Tightness, and Log-Normal Smooth Sensitivity -/

/-- Erratum 1 (`arXiv:2306.15865v5`, Section A.2, lines 738--760): the $t = 1$ conditional update
violates `IsUnitNetworkDP` for every $\varepsilon < 3$. -/
theorem erratum_secA2_network_dp_t1_fails :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4]
    A.IsSymm ∧ A ∈ doublyStochastic ℝ (Fin 2) ∧ IsUnit A ∧
      HasGlobalSensitivity id 1 ∧ max (maxOffDiag A) 1 = 1 ∧
      ∀ ε : ℝ, ε < 3 →
        ¬ IsUnitNetworkDP (fun s₀ : ℝ ↦ A 0 0 * s₀) (fun ν : Fin 1 → ℝ ↦ A 0 1 * ν 0)
          ((TauCeti.Probability.laplaceMeasure 0 1).map (fun d₀ ↦ A 0 0 * d₀)) ε := by
  intro A
  have hDS : A ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i ↦ by fin_cases i <;> norm_num [A, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> norm_num [A, Fin.sum_univ_two]⟩
  have hUnit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num [A])
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A], hDS, hUnit,
    hasGlobalSensitivity_iff.mpr ⟨zero_le_one, fun a b ↦ by simp⟩,
    max_eq_right (maxOffDiag_le zero_le_one fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [A] <;> norm_num),
    fun ε hε hDP ↦ ?_⟩
  rw [isUnitNetworkDP_iff] at hDP
  have hInd := (hDP (0, fun _ ↦ 1) (0, fun _ ↦ 0)
    (by norm_num [Fin.sum_univ_one])).approxIndistinguishableReal
    (measurableSet_Ioi (a := (3 / 4 : ℝ)))
  have hm1 : Measurable (fun d₀ : ℝ ↦ A 0 0 * d₀) := measurable_const.mul measurable_id
  have hprob : ∀ v r : ℝ, (∀ d₀ : ℝ, 3 / 4 < A 0 0 * 0 + A 0 1 * v + A 0 0 * d₀ ↔ r < d₀) →
      0 ≤ r → (networkDPQuery (fun s₀ : ℝ ↦ A 0 0 * s₀) (fun ν : Fin 1 → ℝ ↦ A 0 1 * ν 0)
        ((TauCeti.Probability.laplaceMeasure 0 1).map (fun d₀ ↦ A 0 0 * d₀))
        (0, fun _ ↦ v)).real (Set.Ioi (3 / 4 : ℝ)) = Real.exp (-r) / 2 := fun v r hr hr0 ↦ by
    rw [networkDPQuery_def, map_measureReal_apply (measurable_const_add _) measurableSet_Ioi,
      map_measureReal_apply hm1 ((measurable_const_add _) measurableSet_Ioi),
      show (fun d₀ : ℝ ↦ A 0 0 * d₀) ⁻¹'
          ((fun y : ℝ ↦ A 0 0 * 0 + A 0 1 * v + y) ⁻¹' Set.Ioi (3 / 4 : ℝ)) = Set.Ioi r by
        ext d₀; exact hr d₀,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one hr0]; simp
  have h1 := hprob 1 0 (fun d₀ ↦ by simp [A]) le_rfl
  have h2 := hprob 0 3 (fun d₀ ↦ by
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩) (by norm_num)
  have hle := hInd.1
  rw [h1, h2, neg_zero, Real.exp_zero, add_zero, show Real.exp ε * (Real.exp (-3) / 2) =
    Real.exp (ε - 3) / 2 by rw [sub_eq_add_neg, Real.exp_add]; ring] at hle
  linarith [Real.log_nonneg (by linarith : 1 ≤ Real.exp (ε - 3)), Real.log_exp (ε - 3)]

/-- Companion Erratum 1 ($t \ge 2$ deterministic step): for $t \ge 2$, the conditional update
adds zero fresh noise and violates `IsUnitNetworkDP` for every $\varepsilon \in \mathbb{R}$. -/
theorem erratum_secA2_network_dp_t2_fails (ν_self : ℝ) (ε : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4]
    ¬ IsUnitNetworkDP (fun _ : ℝ ↦ (0 : ℝ)) (fun ν : Fin 1 → ℝ ↦ A 0 1 * ν 0)
        (Measure.dirac (A 0 0 * ν_self)) ε := by
  intro A hDP
  rw [isUnitNetworkDP_iff] at hDP
  have hInd := (hDP (0, fun _ ↦ 1) (0, fun _ ↦ 0)
    (by norm_num [Fin.sum_univ_one])).approxIndistinguishableReal
    (MeasurableSet.singleton (A 0 0 * ν_self + A 0 1))
  have h1 : (networkDPQuery (fun _ : ℝ ↦ (0 : ℝ)) (fun ν : Fin 1 → ℝ ↦ A 0 1 * ν 0)
      (Measure.dirac (A 0 0 * ν_self)) (0, fun _ ↦ 1)).real {A 0 0 * ν_self + A 0 1} = 1 := by
    rw [networkDPQuery_def, map_measureReal_apply (measurable_const_add _)
      (MeasurableSet.singleton _), measureReal_def, Measure.dirac_apply_of_mem (by
        simp [add_comm] : A 0 0 * ν_self ∈ _), ENNReal.toReal_one]
  have hnot : A 0 0 * ν_self ∉ (fun y ↦ 0 + A 0 1 * 0 + y) ⁻¹' {A 0 0 * ν_self + A 0 1} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_zero, zero_add]
    intro h; exact (by norm_num [A] : A 0 1 ≠ 0) (by linarith)
  have h2 : (networkDPQuery (fun _ : ℝ ↦ (0 : ℝ)) (fun ν : Fin 1 → ℝ ↦ A 0 1 * ν 0)
      (Measure.dirac (A 0 0 * ν_self)) (0, fun _ ↦ 0)).real {A 0 0 * ν_self + A 0 1} = 0 := by
    rw [networkDPQuery_def, map_measureReal_apply (measurable_const_add _)
      (MeasurableSet.singleton _), measureReal_def,
      Measure.dirac_apply' _ ((measurable_const_add _) (MeasurableSet.singleton _)),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  have hle := hInd.1; rw [h1, h2, mul_zero, zero_add] at hle; norm_num at hle

private lemma laplaceMeasure_zero_map_neg (b : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 b).map Neg.neg =
      TauCeti.Probability.laplaceMeasure 0 b := by
  ext E hE
  rw [Measure.map_apply measurable_neg hE, TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ (measurable_neg hE), withDensity_apply _ hE,
    ← lintegral_indicator (measurable_neg hE), ← lintegral_indicator hE]
  have hneg_vol : (volume : Measure ℝ).map Neg.neg = volume := by
    have h1 := Real.smul_map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_smul, neg_one_mul] at h1; exact h1
  have hpdf_even : ∀ x, TauCeti.Probability.laplacePDF 0 b (-x) =
      TauCeti.Probability.laplacePDF 0 b x := fun x ↦ by
    rw [TauCeti.Probability.laplacePDF_eq_ofReal, TauCeti.Probability.laplacePDF_eq_ofReal]
    by_cases hb : 0 < b
    · simp [TauCeti.Probability.laplacePDFReal_of_pos hb]
    · simp [TauCeti.Probability.laplacePDFReal_of_nonpos (not_lt.mp hb)]
  have hcongr : (fun x ↦ (Neg.neg ⁻¹' E).indicator (TauCeti.Probability.laplacePDF 0 b) x) =
      fun x ↦ E.indicator (TauCeti.Probability.laplacePDF 0 b) (-x) := by
    ext x; by_cases hx : -x ∈ E
    · rw [Set.indicator_of_mem (show x ∈ Neg.neg ⁻¹' E from hx), Set.indicator_of_mem hx,
        hpdf_even]
    · rw [Set.indicator_of_notMem (show x ∉ Neg.neg ⁻¹' E from hx), Set.indicator_of_notMem hx]
  rw [hcongr]
  exact (⟨measurable_neg, hneg_vol⟩ :
    MeasurePreserving Neg.neg (volume : Measure ℝ) volume).lintegral_comp
    ((TauCeti.Probability.measurable_laplacePDF 0 b).indicator hE)

/-- Erratum 2 (`arXiv:2306.15865v5`, Section A.2, eq. (755)): the marginal inversion equation
$\Pr[\nu_{i, t+1} = x_i] = \Pr[\nu_{i, t} = (A^{-1}\vec{x})_i]$ is false as stated for $n = 2$ and
$A = \begin{pmatrix} 1/4 & 3/4 \\ 3/4 & 1/4 \end{pmatrix}$. -/
theorem erratum_secA2_marginal_inversion_false :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4]
    let μ₀ : Measure (Fin 2 → ℝ) := InformationTheory.laplacePiMeasure (fun _ ↦ 0) 1
    A⁻¹ = !![(-1 / 2 : ℝ), 3 / 2; 3 / 2, -1 / 2] ∧
      (¬ ∃ f : ℝ → ℝ, ∀ x : Fin 2 → ℝ,
        f (x 0) = TauCeti.Probability.laplacePDFReal 0 1 ((A⁻¹ *ᵥ x) 0)) ∧
      (¬ ∃ f : ℝ → ℝ, ∀ x : Fin 2 → ℝ,
        f (x 0) = (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi ((A⁻¹ *ᵥ x) 0))) ∧
      (μ₀.map (fun ν ↦ (A *ᵥ ν) 0)).real (Set.Ioi (0 : ℝ)) = 1 / 2 ∧
      (μ₀.map (fun ν ↦ ν 0)).real (Set.Ioi ((A⁻¹ *ᵥ ![0, 2]) 0)) = Real.exp (-3) / 2 ∧
      (μ₀.map (fun ν ↦ (A *ᵥ (![0, 1] + ν)) 0)).real (Set.Ioi (0 : ℝ)) > 1 / 2 := by
  intro A μ₀
  have hinv : A⁻¹ = !![(-1 / 2 : ℝ), 3 / 2; 3 / 2, -1 / 2] := Matrix.inv_eq_left_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, A] <;> norm_num
  have hx02 : (A⁻¹ *ᵥ ![0, 2]) 0 = 3 := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx00 : (A⁻¹ *ᵥ ![0, 0]) 0 = 0 := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hno_pdf : ¬ ∃ f : ℝ → ℝ, ∀ x : Fin 2 → ℝ,
      f (x 0) = TauCeti.Probability.laplacePDFReal 0 1 ((A⁻¹ *ᵥ x) 0) := by
    rintro ⟨f, hf⟩; have h0 := hf ![0, 0]; have h2 := hf ![0, 2]
    simp only [Matrix.cons_val_zero] at h0 h2
    rw [hx00, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one] at h0
    rw [hx02, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one] at h2
    norm_num at h0 h2; linarith [Real.exp_lt_one_iff.mpr (show (-3 : ℝ) < 0 by norm_num)]
  have hno_tail : ¬ ∃ f : ℝ → ℝ, ∀ x : Fin 2 → ℝ,
      f (x 0) = (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi ((A⁻¹ *ᵥ x) 0)) := by
    rintro ⟨f, hf⟩; have h0 := hf ![0, 0]; have h2 := hf ![0, 2]
    simp only [Matrix.cons_val_zero] at h0 h2
    rw [hx00, TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one le_rfl] at h0
    rw [hx02, TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (by norm_num)] at h2
    norm_num at h0 h2; linarith [Real.exp_lt_one_iff.mpr (show (-3 : ℝ) < 0 by norm_num)]
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have _ :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure zero_lt_one (fun _ : Fin 2 ↦ 0)
  let L : (Fin 2 → ℝ) → ℝ := fun ν ↦ (A *ᵥ ν) 0
  have hL_eq : ∀ ν, L ν = (1 / 4 : ℝ) * ν 0 + (3 / 4 : ℝ) * ν 1 := fun ν ↦ by
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]
  have hL_meas : Measurable L := by
    rw [show L = fun ν ↦ (1 / 4 : ℝ) * ν 0 + (3 / 4 : ℝ) * ν 1 from funext hL_eq]
    exact (measurable_const.mul (measurable_pi_apply 0)).add
      (measurable_const.mul (measurable_pi_apply 1))
  have hmp_prod : MeasurePreserving (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) μ₀
      ((TauCeti.Probability.laplaceMeasure 0 1).prod
        (TauCeti.Probability.laplaceMeasure 0 1)) := by
    rw [show μ₀ = Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure (0 : ℝ) 1 from
      InformationTheory.laplacePiMeasure_def _ _]
    exact MeasureTheory.measurePreserving_piFinTwo _
  have hL_symm : (μ₀.map L).map Neg.neg = μ₀.map L := by
    have hsymm : μ₀.map (fun ν ↦ -ν) = μ₀ := by
      have hneg : (μ₀.map (fun ν i ↦ -ν i)) =
          Measure.pi fun _ : Fin 2 ↦ (TauCeti.Probability.laplaceMeasure 0 1).map Neg.neg :=
        Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)
      change μ₀.map (fun ν i ↦ -ν i) = μ₀
      rw [hneg]; simp_rw [laplaceMeasure_zero_map_neg]; rfl
    rw [Measure.map_map measurable_neg hL_meas,
      show Neg.neg ∘ L = L ∘ (fun ν ↦ -ν) by ext ν; simp [hL_eq]; ring,
      ← Measure.map_map hL_meas measurable_neg, hsymm]
  have hsing : (μ₀.map L) {0} = 0 := by
    rw [Measure.map_apply hL_meas (MeasurableSet.singleton 0)]
    have hm_set : MeasurableSet {p : ℝ × ℝ | (1 / 4 : ℝ) * p.1 + (3 / 4 : ℝ) * p.2 = 0} :=
      measurableSet_eq_fun ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)) measurable_const
    rw [show L ⁻¹' {0} = (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) ⁻¹'
        {p : ℝ × ℝ | (1 / 4 : ℝ) * p.1 + (3 / 4 : ℝ) * p.2 = 0} by ext ν; simp [hL_eq],
      hmp_prod.measure_preimage hm_set.nullMeasurableSet, Measure.prod_apply_symm hm_set]
    have hzero_slice : ∀ y : ℝ, TauCeti.Probability.laplaceMeasure (0 : ℝ) 1
        {x : ℝ | (4⁻¹ : ℝ) * x + (3 / 4 : ℝ) * y = 0} = 0 := fun y ↦ by
      rw [show {x : ℝ | (4⁻¹ : ℝ) * x + (3 / 4 : ℝ) * y = 0} = {-3 * y} by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
        TauCeti.Probability.laplaceMeasure_eq_withDensity,
        withDensity_apply _ (MeasurableSet.singleton _),
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
    simp [hzero_slice]
  have _ : IsProbabilityMeasure (μ₀.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).mpr inferInstance
  have hIoi : (μ₀.map L).real (Set.Ioi 0) = 1 / 2 := by
    have heq_neg : (μ₀.map L) (Set.Iio 0) = (μ₀.map L) (Set.Ioi 0) := by
      conv_lhs => rw [← hL_symm, Measure.map_apply measurable_neg measurableSet_Iio]
      rw [show Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 by ext y; simp]
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 ∪ {0} = Set.univ := by
      ext y; rcases lt_trichotomy y 0 with h | rfl | h <;> simp [*]
    have hsum : (2 : ℝ≥0∞) * (μ₀.map L) (Set.Ioi 0) = 1 := by
      have h1 := measure_union (μ := μ₀.map L) (s₁ := Set.Iio (0 : ℝ) ∪ Set.Ioi 0) (s₂ := {0})
        (Set.disjoint_singleton_right.mpr (by simp)) (MeasurableSet.singleton 0)
      have h2 := measure_union (μ := μ₀.map L) (s₁ := Set.Iio (0 : ℝ)) (s₂ := Set.Ioi 0)
        (Set.disjoint_left.mpr fun y h1 h2 ↦ lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2))
        measurableSet_Ioi
      rw [hunion, measure_univ, hsing, add_zero] at h1; rw [two_mul, h1, h2, heq_neg]
    have hhalf : (μ₀.map L) (Set.Ioi 0) = 2⁻¹ := by
      rw [← one_mul ((μ₀.map L) (Set.Ioi 0)), ← ENNReal.inv_mul_cancel (by norm_num)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), mul_assoc, hsum, mul_one]
    rw [measureReal_def, hhalf, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hRHS : (μ₀.map (fun ν ↦ ν 0)).real (Set.Ioi ((A⁻¹ *ᵥ ![0, 2]) 0)) = Real.exp (-3) / 2 := by
    rw [hx02, show (μ₀.map (fun ν ↦ ν 0)) = μ₀.map (Function.eval 0) from rfl,
      InformationTheory.laplacePiMeasure_map_eval zero_lt_one _ 0,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (by norm_num)]; simp
  have hshift : (μ₀.map (fun ν ↦ (A *ᵥ (![0, 1] + ν)) 0)).real (Set.Ioi 0) > 1 / 2 := by
    rw [show (fun ν : Fin 2 → ℝ ↦ (A *ᵥ (![0, 1] + ν)) 0) = (fun y ↦ (3 / 4 : ℝ) + y) ∘ L by
        ext ν; simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]; ring,
      ← Measure.map_map (measurable_const_add _) hL_meas,
      map_measureReal_apply (measurable_const_add _) measurableSet_Ioi,
      show (fun y : ℝ ↦ (3 / 4 : ℝ) + y) ⁻¹' Set.Ioi 0 = Set.Ioi (-3 / 4 : ℝ) by
        ext y; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro <;> linarith,
      show Set.Ioi (-3 / 4 : ℝ) = Set.Ioi 0 ∪ Set.Ioc (-3 / 4 : ℝ) 0 by
        ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hy ↦ (lt_or_ge 0 y).elim Or.inl fun h0 ↦ Or.inr ⟨hy, h0⟩,
          fun h ↦ h.elim (fun hy ↦ by linarith) fun ⟨hy, _⟩ ↦ hy⟩,
      measureReal_union (Set.disjoint_left.mpr fun y h1 h2 ↦ by
        linarith [Set.mem_Ioi.mp h1, Set.mem_Ioc.mp h2]) measurableSet_Ioc, hIoi]
    have hlap_Ioc : ∀ a : ℝ, a < 0 →
        0 < TauCeti.Probability.laplaceMeasure (0 : ℝ) 1 (Set.Ioc a 0) := fun a ha ↦ by
      have hreal : 0 < (TauCeti.Probability.laplaceMeasure (0 : ℝ) 1).real (Set.Ioc a 0) := by
        rw [show Set.Ioc a 0 = Set.Iic 0 \ Set.Iic a by ext x; simp,
          measureReal_sdiff (Set.Iic_subset_Iic.mpr ha.le) measurableSet_Iic (measure_ne_top _ _),
          TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le zero_lt_one le_rfl,
          TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le zero_lt_one ha.le]
        simp only [sub_self, Real.exp_zero, sub_zero, div_one]
        linarith [Real.exp_lt_exp.mpr ha, Real.exp_zero]
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; simp [measureReal_def, h0] at hreal
    have hpos : 0 < (μ₀.map L).real (Set.Ioc (-3 / 4 : ℝ) 0) := by
      let R : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioc (-1 : ℝ) 0, Set.Ioc (-1 / 2 : ℝ) 0]
      have hR_sub : R ⊆ L ⁻¹' Set.Ioc (-3 / 4 : ℝ) 0 := fun ν hν ↦ by
        have h0 := hν 0 (Set.mem_univ 0); have h1 := hν 1 (Set.mem_univ 1)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioc] at h0 h1
        rw [Set.mem_preimage, Set.mem_Ioc, hL_eq]; constructor <;> linarith
      have hR_pos : 0 < μ₀ R := by
        change 0 < InformationTheory.laplacePiMeasure (fun _ : Fin 2 ↦ (0 : ℝ)) 1 R
        rw [InformationTheory.laplacePiMeasure_pi, Fin.prod_univ_two]
        exact ENNReal.mul_pos (hlap_Ioc (-1) (by norm_num)).ne'
          (hlap_Ioc (-1 / 2) (by norm_num)).ne'
      rw [measureReal_def]
      exact ENNReal.toReal_pos ((Measure.map_apply hL_meas measurableSet_Ioc).symm ▸
        lt_of_lt_of_le hR_pos (measure_mono hR_sub)).ne' (measure_ne_top _ _)
    linarith
  exact ⟨hinv, hno_pdf, hno_tail, hIoi, hRHS, hshift⟩

/-- `Matrix.completeConsensus (Fin n)` is doubly stochastic. -/
theorem completeConsensus_mem_doublyStochastic (n : ℕ) :
    Matrix.completeConsensus (Fin n) ∈ doublyStochastic ℝ (Fin n) := by
  rw [doublyStochastic_eq_rowStochastic_inf_colStochastic]
  exact ⟨Matrix.completeConsensus_mem_rowStochastic, Matrix.completeConsensus_mem_colStochastic⟩

/-- `spectralBeta` of `Matrix.completeConsensus (Fin n)` is identically `0`. -/
theorem spectralBeta_completeConsensus_eq_zero (n : ℕ) :
    spectralBeta (Matrix.completeConsensus (Fin n)) (Matrix.isSymm_completeConsensus (Fin n)) =
      0 := by
  by_cases hn2 : 2 ≤ n
  · set A := Matrix.completeConsensus (Fin n)
    have hA : A.IsSymm := Matrix.isSymm_completeConsensus (Fin n)
    have hDS : A ∈ doublyStochastic ℝ (Fin n) := completeConsensus_mem_doublyStochastic n
    set hH := Matrix.isHermitian_iff_isSymm.mpr hA
    have hn_pos : (0 : ℝ) < n := by positivity
    let σ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k₀ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨0, by omega⟩
    have heig_nonneg : ∀ k : Fin (Fintype.card (Fin n)), 0 ≤ hH.eigenvalues₀ k := fun k ↦ by
      rw [show hH.eigenvalues₀ k = hH.eigenvalues (σ k) by
        simp [Matrix.IsHermitian.eigenvalues, σ], hH.eigenvalues_eq (σ k)]
      simp only [RCLike.re_to_real, star_trivial, dotProduct]
      have hmul : ∀ i : Fin n, (A *ᵥ ⇑(hH.eigenvectorBasis (σ k))) i =
          (n : ℝ)⁻¹ * ∑ j : Fin n, hH.eigenvectorBasis (σ k) j := fun i ↦ by
        simpa [A, Fintype.card_fin] using
          Matrix.completeConsensus_mulVec_apply (⇑(hH.eigenvectorBasis (σ k))) i
      simp_rw [hmul, ← Finset.sum_mul, show ∀ x : ℝ, x * ((n : ℝ)⁻¹ * x) = (n : ℝ)⁻¹ * x ^ 2 by
        intro x; ring]
      exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    have heig0 : hH.eigenvalues₀ k₀ = 1 := by
      have hle : hH.eigenvalues₀ k₀ ≤ 1 :=
        (le_abs_self _).trans (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hA hDS k₀)
      have hge : 1 ≤ hH.eigenvalues₀ k₀ := by
        have _ : NeZero n := ⟨by omega⟩
        obtain ⟨j, hj⟩ : ∃ j : Fin n, ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : unitConsensusVec n = 0 := by
            rw [← hH.eigenvectorBasis.sum_repr' (unitConsensusVec n)]; simp [hall]
          have hn1 := norm_unitConsensusVec n; rw [h0, norm_zero] at hn1; norm_num at hn1
        have heig_j : hH.eigenvalues j = 1 := by
          have h12 : ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ =
              hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ := calc
            ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ
                = ⟪hH.eigenvectorBasis j, toEuclid (A *ᵥ (unitConsensusVec n).ofLp)⟫_ℝ := by
                  rw [mulVec_unitConsensusVec hDS, toEuclid_ofLp]
            _ = ⟪toEuclid (A *ᵥ (hH.eigenvectorBasis j).ofLp), unitConsensusVec n⟫_ℝ :=
                  inner_toEuclid_mulVec_symm hA _ _
            _ = hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ := by
                  rw [hH.mulVec_eigenvectorBasis j, toEuclid_smul, toEuclid_ofLp,
                    inner_smul_left, conj_trivial]
          exact (mul_right_cancel₀ hj (by linarith)).symm
        rw [show hH.eigenvalues j = hH.eigenvalues₀ (σ.symm j) by
          simp [Matrix.IsHermitian.eigenvalues, σ]] at heig_j
        linarith [hH.eigenvalues₀_antitone (by simp [k₀] : k₀ ≤ σ.symm j)]
      exact le_antisymm hle hge
    have htrace : ∑ k : Fin (Fintype.card (Fin n)), hH.eigenvalues₀ k = 1 := by
      have htr1 : A.trace = 1 := by
        rw [Matrix.trace]; simp only [Matrix.diag_apply, A, Matrix.completeConsensus_apply,
          Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hn_pos.ne'
      have htr2 : A.trace = ∑ j : Fin n, hH.eigenvalues j := by
        simpa using hH.trace_eq_sum_eigenvalues
      rw [htr1, ← Equiv.sum_comp σ hH.eigenvalues] at htr2; rw [htr2]
      exact (Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.IsHermitian.eigenvalues, σ]).symm
    have htail_zero : ∀ k : Fin (Fintype.card (Fin n)), 1 ≤ k.val → hH.eigenvalues₀ k = 0 := by
      have htail_sum : ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues₀ k = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), heig0] at htrace; linarith
      exact fun k hk ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ heig_nonneg m).mp htail_sum k
        (Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hk; simp [k₀] at hk, Finset.mem_univ k⟩)
    rw [spectralBeta_eq_sup_tail A hA hn2]
    exact le_antisymm
      (Finset.sup'_le _ _ fun k hk ↦ by rw [htail_zero k (Finset.mem_filter.mp hk).2, abs_zero])
      ((abs_nonneg _).trans (Finset.le_sup' (f := fun k ↦ |hH.eigenvalues₀ k|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.cast (Fintype.card_fin n).symm
          ⟨1, by omega⟩), by simp⟩)))
  · rw [spectralBeta_def]; simp [hn2]

/-- Erratum 3 (`arXiv:2306.15865v5`, Section 3.1 "Tightness of Analysis", line 455, and
`\label{supp:eq:mvue_total_bound}`, line 730): on $K_n$, $\beta^\star(A) = 0$ and for $t \ge 1$
with $d_j \sim \mathrm{Lap}(0, 1/\varepsilon)$, exact MSE is $2 / \varepsilon^2$ and
$\mathrm{TE} \le \sqrt{2} / \varepsilon < \sqrt{2n} / \varepsilon$ for $n \ge 2$. -/
theorem erratum_mvue_tightness_complete_graph {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε)
    (s : Fin n → ℝ) {d : Fin n → Ω → ℝ}
    (hd_law : ∀ j : Fin n, HasLaw (d j) (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) {t : ℕ} (ht : 1 ≤ t) :
    let A := Matrix.completeConsensus (Fin n)
    let hA := Matrix.isSymm_completeConsensus (Fin n)
    A ∈ doublyStochastic ℝ (Fin n) ∧ spectralBeta A hA = 0 ∧
      (∫ ω, ‖toEuclid (privateMVUE A id s (fun j ↦ d j ω) t) -
          consensusVec n (centralizedMVUE id s)‖ ^ 2 ∂P = 2 / ε ^ 2) ∧
      expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE id s) ≤ Real.sqrt 2 / ε ∧
      (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat id s +
        Real.sqrt (∑ j : Fin n, variance (d j) P) *
          (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) =
        Real.sqrt (2 * (n : ℝ)) / ε) ∧
      expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE id s) < Real.sqrt (2 * (n : ℝ)) / ε ∧
      Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (k : ℝ)) / ε) atTop atTop := by
  intro A hA
  have hn_pos : (0 : ℝ) < n := by positivity
  have hβ : spectralBeta A hA = 0 := spectralBeta_completeConsensus_eq_zero n
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have hL2 : ∀ j : Fin n, MemLp (d j) 2 P :=
    fun j ↦ (hd_law j).memLp (memLp_two_id_laplaceMeasure_zero (1 / ε))
  have hvar : ∀ j : Fin n, variance (d j) P = 2 / ε ^ 2 := fun j ↦ by
    rw [(hd_law j).variance_eq, TauCeti.Probability.variance_id_laplaceMeasure hb 0]; ring
  have hcoord : ∀ ω : Ω, ∀ i : Fin n,
      (privateMVUE A id s (fun j ↦ d j ω) t - (fun _ : Fin n ↦ centralizedMVUE id s)) i =
        (n : ℝ)⁻¹ * ∑ j : Fin n, d j ω := fun ω i ↦ by
    rw [Pi.sub_apply, privateMVUE_eq_pow_mulVec, Matrix.completeConsensus_pow ht,
      Matrix.completeConsensus_mulVec_apply, Fintype.card_fin]
    simp only [Pi.add_apply, statVec_apply, id_eq, Finset.sum_add_distrib, mul_add,
      centralizedMVUE_def]; ring
  have hmse : ∫ ω, ‖toEuclid (privateMVUE A id s (fun j ↦ d j ω) t) -
      consensusVec n (centralizedMVUE id s)‖ ^ 2 ∂P = 2 / ε ^ 2 := by
    simp_rw [show ∀ ω : Ω, ‖toEuclid (privateMVUE A id s (fun j ↦ d j ω) t) -
        consensusVec n (centralizedMVUE id s)‖ ^ 2 = (n : ℝ)⁻¹ * (∑ j : Fin n, d j ω) ^ 2 from
      fun ω ↦ by
        rw [consensusVec_eq_toEuclid, ← toEuclid_sub, norm_toEuclid_sq]
        simp only [hcoord ω, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow]; field_simp [hn_pos.ne']]
    rw [integral_const_mul, integral_sq_sum_eq_sum_variance hL2 (fun j ↦ by
      rw [(hd_law j).integral_eq, TauCeti.Probability.integral_id_laplaceMeasure hb 0]) huncorr]
    simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hte_le : expectedL2Error P (fun ω ↦ privateMVUE A id s (fun j ↦ d j ω) t)
      (fun _ _ ↦ centralizedMVUE id s) ≤ Real.sqrt 2 / ε := by
    have hL2_norm : MemLp (fun ω ↦ ‖toEuclid (privateMVUE A id s (fun j ↦ d j ω) t) -
        consensusVec n (centralizedMVUE id s)‖) 2 P := by
      rw [show (fun ω ↦ ‖toEuclid (privateMVUE A id s (fun j ↦ d j ω) t) -
            consensusVec n (centralizedMVUE id s)‖) =
          fun ω ↦ ‖toEuclid (A *ᵥ (fun j ↦ d j ω))‖ from funext fun ω ↦ by
        rw [consensusVec_eq_toEuclid, ← toEuclid_sub]; congr 2; ext i
        rw [hcoord ω i, Matrix.completeConsensus_mulVec_apply, Fintype.card_fin]]
      exact memLp_pow_mulVec A hL2
    rw [expectedL2Error_def, ← consensusVec_eq_toEuclid]
    exact (integral_le_sqrt_integral_sq hL2_norm).trans_eq (by
      rw [hmse, Real.sqrt_div (by norm_num), Real.sqrt_sq hε.le])
  have hrhs : Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) * spectralBeta A hA ^ t * maxAbsStat id s +
      Real.sqrt (∑ j : Fin n, variance (d j) P) *
        (1 + Real.sqrt ((n : ℝ) - 1) * spectralBeta A hA ^ t) =
      Real.sqrt (2 * (n : ℝ)) / ε := by
    rw [show spectralBeta A hA ^ t = 0 by rw [hβ, zero_pow (by omega)],
      mul_zero, zero_mul, zero_add, mul_zero, add_zero, mul_one]
    simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (n : ℝ) * (2 / ε ^ 2) = (2 * (n : ℝ)) / ε ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
  exact ⟨completeConsensus_mem_doublyStochastic n, hβ, hmse, hte_le, hrhs,
    lt_of_le_of_lt hte_le (div_lt_div_of_pos_right
      (Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 2 < 2 * n by omega))) hε),
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num))).atTop_div_const hε⟩

/-- Log-normal exact smooth sensitivity note (`arXiv:2306.15865v5`, Section 3.1, eq. (9), line
443): exact $\gamma$-smooth sensitivity for
$\xi(s) = \log s$ over $s' > 0$ is unbounded above. -/
theorem not_bddAbove_smoothSensitivity_log (γ : ℝ) {s : ℝ} (hs : 0 < s) :
    ¬ BddAbove {v : ℝ | ∃ k > 0, ∃ s' > 0, |s' - s| = k ∧
      v = Real.exp (-γ * k) * |Real.log s' - Real.log s|} := by
  rintro ⟨M, hM⟩
  set c₀ := Real.exp (-|γ| * s); set C := max 1 ((M + 1) / c₀); set s' := s * Real.exp (-C)
  have hc₀ : 0 < c₀ := Real.exp_pos _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs'_lt : s' < s := by
    simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith)) hs
  set k : ℝ := s - s'; have hk_pos : 0 < k := sub_pos.mpr hs'_lt
  have hlog : |Real.log s' - Real.log s| = C := by
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]; simp [abs_of_pos hC_pos]
  have hexp_ge : c₀ ≤ Real.exp (-γ * k) := Real.exp_le_exp.mpr <| by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self γ)) hk_pos.le
    nlinarith [abs_nonneg γ, (show k ≤ s by linarith [mul_pos hs (Real.exp_pos (-C))])]
  have hle := hM ⟨k, hk_pos, s', mul_pos hs (Real.exp_pos _),
    by rw [abs_of_neg (sub_neg.mpr hs'_lt)]; ring, rfl⟩
  rw [hlog] at hle
  have hmul : M + 1 ≤ c₀ * C := (div_le_iff₀' hc₀).mp (le_max_right _ _)
  linarith [hmul.trans (mul_le_mul_of_nonneg_right hexp_ge hC_pos.le)]

end Papers.arxiv_2306_15865
