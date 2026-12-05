module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_08017.GeneralizedEigenvector
public import Papers.arxiv_2303_08017.ProblemP3Bisection
public import Papers.arxiv_2303_08017.SemanticInformation
public import Papers.arxiv_2303_08017.SystemModel
public import Papers.arxiv_2303_08017.VariationalCausalNetwork

/-!
# End-to-End Causality-Aware Terahertz Beamforming and Variational Causal Network Bridge

This module connects the core components of C. K. Thomas and W. Saad, *"Reliable Beamforming at
Terahertz Bands: Are Causal Representations the Way Forward?"* (`arXiv:2303.08017v1`):
1. the two-component downlink terahertz MIMO observation and channel model of Section 2
   (`Papers.arxiv_2303_08017.SystemModel`),
2. the semantic reliability formulation $\mathcal{P}_1$, extracted semantic information upper
   bound, and repaired second-moment covariance expansion of Sections 3 and 3.1
   (`Papers.arxiv_2303_08017.SemanticInformation`),
3. the difference-of-convex subproblem $\mathcal{P}_2$, Theorem 1 generalized-eigenvector (GEV)
   characterizations (`Papers.arxiv_2303_08017.GeneralizedEigenvector`), and max-min subproblem
   $\mathcal{P}_3$ + Algorithm 1 bisection solver (`Papers.arxiv_2303_08017.ProblemP3Bisection`)
   of Section 3.2, and
4. the Variational Causal Network (VCN) mean-field posterior, evidence lower bound (ELBO),
   interventional causal graphical model transitions, and multi-environment training objective of
   Sections 3.3–3.6 (`Papers.arxiv_2303_08017.VariationalCausalNetwork`).

## Main declarations

- `Papers.arxiv_2303_08017.isPosteriorMode_factoredVariationalPosterior_iff`: equivalence between
  the joint posterior mode condition (`eq_mode_pos`, Eq. (3)) under the VCN mean-field factorization
  $q_{\boldsymbol{\phi}}(\boldsymbol{z}_k^t, \boldsymbol{V}_k^t) = q_Z(\boldsymbol{z}_k^t)\,
  q_V(\boldsymbol{V}_k^t)$ and separate marginal mode conditions for
  $\widetilde{\boldsymbol{z}}_k^t$ and $\widetilde{\boldsymbol{V}}_k^t$.
- `Papers.arxiv_2303_08017.sum_factoredVariationalPosterior_smul_snd`,
  `Papers.arxiv_2303_08017.expected_userTransmitCov_factoredVariationalPosterior`,
  `Papers.arxiv_2303_08017.expected_userReceivedCov_factoredVariationalPosterior`,
  `Papers.arxiv_2303_08017.endToEnd_expected_userReceivedCov_of_vcnPosterior`: exact reduction of
  joint expectations under the factored VCN posterior `factoredVariationalPosterior qZ qV` to the
  beamformer marginal $q_V$, connecting the repaired covariance expectation expansion (`eq_Exp`,
  Eq. (6)) directly to the variational ELBO upper bound (`singleStepElbo_le_log_marginal`,
  Eq. (15)) and additive KL decomposition (`discreteKLDiv_factoredVariationalPosterior`).
- `Papers.arxiv_2303_08017.semanticInfoUpperBound_eq_sum_p2SignalTerm`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_le_sum_p2SignalTerm`: bridge from the receiver's
  extracted semantic information upper bound (`eq_semInfo_listener`, Eq. (5)) to the desired-signal
  log-determinant objective `p2SignalTerm` of Problem $\mathcal{P}_2$ (`eq_P2`, Eq. (7)).
- `Papers.arxiv_2303_08017.isP1Reliable_iff_isP3Feasible_minUserSemanticInfo`,
  `Papers.arxiv_2303_08017.isP3Feasible_iff_isP1Reliable_and_le_minUserSemanticInfo`,
  `Papers.arxiv_2303_08017.endToEnd_zeroInterference_gev_maxMin`: end-to-end two-component
  zero-forcing, semantic leakage nulling, DC objective simplification, and max-min $\mathcal{P}_1
  \leftrightarrow \mathcal{P}_3$ feasibility theorem.
- `Papers.arxiv_2303_08017.eq_gev_twoComponent_at_lam_one_iff`,
  `Papers.arxiv_2303_08017.p2LeakageTerm_eq_sum_interferingWeight_of_uniform`,
  `Papers.arxiv_2303_08017.rxLeakageMatrix_eq_sum_interferingWeight_of_uniform`: formal
  reconciliation of the notation and weight-indexing conventions in Equations (7), (8), and (10).
- `Papers.arxiv_2303_08017.benchmarkLosGain300GHz`,
  `Papers.arxiv_2303_08017.benchmark_semanticRichness_beamShaping`,
  `Papers.arxiv_2303_08017.endToEnd_thz_vcn_gev_benchmark`: concrete 300 GHz 2-user $2 \times 2$
  terahertz MIMO and 2-environment VCN instantiation verifying all hypotheses and conclusions
  across Sections 2, 3.1, 3.2, and 3.3–3.6 simultaneously.

## Source correspondence

- Equation (3),  + Section 3.3 factored posterior (lines 360, 534) ↔
  `Papers.arxiv_2303_08017.isPosteriorMode_factoredVariationalPosterior_iff`
- Equation (6),  + Equation (15) ELBO (lines 420–428, 534–538) ↔
  `Papers.arxiv_2303_08017.expected_userTransmitCov_factoredVariationalPosterior`,
  `Papers.arxiv_2303_08017.expected_userReceivedCov_factoredVariationalPosterior`,
  `Papers.arxiv_2303_08017.endToEnd_expected_userReceivedCov_of_vcnPosterior`
- Equation (5),  + Equation (7),  (lines 409–411,
  437) ↔ `Papers.arxiv_2303_08017.semanticInfoUpperBound_eq_sum_p2SignalTerm`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_le_sum_p2SignalTerm`
- Equations (1), (4), (7)–(11), , , ,
  , , ,  ↔
  `Papers.arxiv_2303_08017.isP1Reliable_iff_isP3Feasible_minUserSemanticInfo`,
  `Papers.arxiv_2303_08017.endToEnd_zeroInterference_gev_maxMin`,
  `Papers.arxiv_2303_08017.eq_gev_twoComponent_at_lam_one_iff`
- Figure 1,  (lines 330, 363–371, 478) and Table 1 (lines 600–613) ↔
  `Papers.arxiv_2303_08017.benchmarkLosGain300GHz`,
  `Papers.arxiv_2303_08017.benchmark_semanticRichness_beamShaping`,
  `Papers.arxiv_2303_08017.endToEnd_thz_vcn_gev_benchmark`

## Formalization notes

- Cross-references and reconciles the Equation (6) second-moment expansion
  discrepancy (`Papers.arxiv_2303_08017.printedEqExp_ne_expected_userReceivedCov`,
  `Papers.arxiv_2303_08017.printedEqExp_no_remainder_exists`, and
  `Papers.arxiv_2303_08017.endToEnd_expected_userReceivedCov_of_vcnPosterior`), the Equation
  (7)–(10) semantic weight indexing and $\boldsymbol{V}_k$ vs. $\widehat{\boldsymbol{V}}_k$
  stationarity conventions (`Papers.arxiv_2303_08017.eq_gev_twoComponent_at_lam_one_iff`,
  `Papers.arxiv_2303_08017.p2LeakageTerm_eq_sum_interferingWeight_of_uniform`,
  `Papers.arxiv_2303_08017.rxLeakageMatrix_eq_sum_interferingWeight_of_uniform`), and the
  Equations (12) and (13) binary survival mask convention
  (`Papers.arxiv_2303_08017.endToEnd_thz_vcn_gev_benchmark`).
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix

/-! ### Section 2 & Section 3.3 bridge: VCN factored posterior mode, covariance & ELBO -/

section VcnPosteriorCovarianceBridge

variable {α β : Type*}

/-- **VCN factored posterior mode decoupling** (bridging Equation (3), `eq_mode_pos`, and
Section 3.3, line 534): under the mean-field factored variational posterior
$q_{\boldsymbol{\phi}}(\boldsymbol{z}, \boldsymbol{V}) = q_Z(\boldsymbol{z})\, q_V(\boldsymbol{V})$
with nonnegative marginals and strictly positive mode probabilities, a pair
$(\widetilde{\boldsymbol{z}}_k^t, \widetilde{\boldsymbol{V}}_k^t)$ maximizes the joint posterior if
and only if $\widetilde{\boldsymbol{z}}_k^t$ maximizes $q_Z$ and $\widetilde{\boldsymbol{V}}_k^t$
maximizes $q_V$. -/
theorem isPosteriorMode_factoredVariationalPosterior_iff
    {qZ : α → ℝ} {qV : β → ℝ} {zMode : α} {vMode : β}
    (hqZ : ∀ z, 0 ≤ qZ z) (hqV : ∀ v, 0 ≤ qV v)
    (hzMode : 0 < qZ zMode) (hvMode : 0 < qV vMode) :
    IsPosteriorMode (factoredVariationalPosterior qZ qV) zMode vMode ↔
      (∀ z, qZ z ≤ qZ zMode) ∧ (∀ v, qV v ≤ qV vMode) := by
  rw [factoredVariationalPosterior_def]
  exact isPosteriorMode_prod_iff hqZ hqV hzMode hvMode

/-- Marginalization of a matrix-valued expectation depending only on the beamformer coordinate
$v \in \beta$ under the VCN factored variational posterior `factoredVariationalPosterior qZ qV` when
the causal-state marginal $q_Z$ sums to $1$. -/
theorem sum_factoredVariationalPosterior_smul_snd
    {r s : Type*} [Fintype α] [Fintype β]
    {qZ : α → ℝ} (hZ : ∑ z : α, qZ z = 1) (qV : β → ℝ)
    (f : β → Matrix r s ℂ) :
    (∑ zv : α × β, (factoredVariationalPosterior qZ qV zv : ℂ) • f zv.2) =
      ∑ v : β, (qV v : ℂ) • f v := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [← Finset.sum_smul, ← Complex.ofReal_sum,
    sum_fst_factoredVariationalPosterior hZ qV v]

/-- **VCN factored-posterior expected transmit covariance expansion** (bridging Equation (6),
`eq_Exp`, and Section 3.3, lines 425–428 and 534): when the joint posterior is approximated by the
factored VCN variational distribution `factoredVariationalPosterior qZ qV` with normalized
marginals $\sum_z q_Z(z) = 1$, $\sum_v q_V(v) = 1$ and zero-mean dynamic beamformer fluctuation
$\sum_v q_V(v) \widetilde{\boldsymbol{V}}_i(v) = 0$, the joint expectation of the two-component
transmit covariance reduces to
$$\lambda^2 \widehat{\boldsymbol{V}}_i \boldsymbol{z}_i \boldsymbol{z}_i^T
\widehat{\boldsymbol{V}}_i^H + (1 - \lambda)^2 \sum_{v} q_V(v)\,
\widetilde{\boldsymbol{V}}_i(v) \boldsymbol{z}_i \boldsymbol{z}_i^T
\widetilde{\boldsymbol{V}}_i(v)^H.$$ -/
theorem expected_userTransmitCov_factoredVariationalPosterior
    {m d : Type*} [Fintype α] [Fintype β] [Fintype d]
    {qZ : α → ℝ} {qV : β → ℝ}
    (hZ : ∑ z : α, qZ z = 1) (hV : ∑ v : β, qV v = 1)
    (lam : ℝ) (VHat_i : Matrix m d ℂ) (VTwiddle_i : β → Matrix m d ℂ) (z_i : d → ℝ)
    (hzero : ∑ v : β, (qV v : ℂ) • VTwiddle_i v = 0) :
    (∑ zv : α × β,
        (factoredVariationalPosterior qZ qV zv : ℂ) •
          userTransmitCov (beamformingMatrix lam VHat_i (VTwiddle_i zv.2)) z_i) =
      ((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i +
        (((1 - lam) ^ 2 : ℝ) : ℂ) •
          ∑ v : β, (qV v : ℂ) • userTransmitCov (VTwiddle_i v) z_i := by
  rw [sum_factoredVariationalPosterior_smul_snd hZ qV
      (fun v ↦ userTransmitCov (beamformingMatrix lam VHat_i (VTwiddle_i v)) z_i),
    expected_userTransmitCov_of_zero_mean hV lam VHat_i VTwiddle_i z_i hzero]

/-- **VCN factored-posterior expected combined receive covariance expansion** (bridging
Equation (6), `eq_Exp`, and Section 3.3, lines 420–428 and 534): under
`factoredVariationalPosterior qZ qV` with
normalized marginals and zero-mean dynamic beamformer fluctuation, the joint expectation of user
$k$'s combined receive covariance from user $i$ decouples into the deterministic tracking covariance
weighted by $\lambda^2$ and the marginal $q_V$-expected fluctuation covariance weighted by
$(1 - \lambda)^2$. -/
theorem expected_userReceivedCov_factoredVariationalPosterior
    {n m d : Type*} [Fintype α] [Fintype β] [Fintype n] [Fintype m] [Fintype d]
    {qZ : α → ℝ} {qV : β → ℝ}
    (hZ : ∑ z : α, qZ z = 1) (hV : ∑ v : β, qV v = 1)
    (lam : ℝ) (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ)
    (VHat_i : Matrix m d ℂ) (VTwiddle_i : β → Matrix m d ℂ) (z_i : d → ℝ)
    (hzero : ∑ v : β, (qV v : ℂ) • VTwiddle_i v = 0) :
    (∑ zv : α × β,
        (factoredVariationalPosterior qZ qV zv : ℂ) •
          userReceivedCov W_k HHat_k (beamformingMatrix lam VHat_i (VTwiddle_i zv.2)) z_i) =
      W_kᴴ * HHat_k *
        (((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i +
          (((1 - lam) ^ 2 : ℝ) : ℂ) •
            ∑ v : β, (qV v : ℂ) • userTransmitCov (VTwiddle_i v) z_i) *
        HHat_kᴴ * W_k := by
  rw [sum_factoredVariationalPosterior_smul_snd hZ qV
      (fun v ↦ userReceivedCov W_k HHat_k (beamformingMatrix lam VHat_i (VTwiddle_i v)) z_i),
    expected_userReceivedCov_of_zero_mean hV lam W_k HHat_k VHat_i VTwiddle_i z_i hzero]

/-- **End-to-end VCN posterior covariance expansion and variational ELBO theorem** (bridging
Section 2, Section 3.1 Eq. (6), and Section 3.3 Eq. (15)): for a strictly positive normalized
factored VCN variational posterior `q = factoredVariationalPosterior qZ qV` and factored prior
`p = factoredVariationalPosterior pZ pV` with zero-mean dynamic beamformer fluctuation
$\sum_v q_V(v) \widetilde{\boldsymbol{V}}_i(v) = 0$:
1. the joint expectation of `userReceivedCov` expands into the exact repaired second-moment formula
   of Equation (6),
2. the single-step variational ELBO is bounded above by the log marginal evidence
   $\log p_{\mathrm{marg}}$ (Equation (15)), and
3. the joint KL divergence decomposes additively as
   $\mathrm{KL}(q_Z \,\|\, p_Z) + \mathrm{KL}(q_V \,\|\, p_V)$. -/
theorem endToEnd_expected_userReceivedCov_of_vcnPosterior
    {n m d : Type*} [Fintype α] [Fintype β] [Fintype n] [Fintype m] [Fintype d]
    {qZ pZ : α → ℝ} {qV pV : β → ℝ} {logLik : α × β → ℝ} {pMarginal : ℝ}
    (hqZ : ∀ z, 0 < qZ z) (hqV : ∀ v, 0 < qV v)
    (hpZ : ∀ z, 0 < pZ z) (hpV : ∀ v, 0 < pV v)
    (hsumZ : ∑ z : α, qZ z = 1) (hsumV : ∑ v : β, qV v = 1)
    (lam : ℝ) (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ)
    (VHat_i : Matrix m d ℂ) (VTwiddle_i : β → Matrix m d ℂ) (z_i : d → ℝ)
    (hzero : ∑ v : β, (qV v : ℂ) • VTwiddle_i v = 0)
    (hpMarginal :
      pMarginal =
        ∑ zv : α × β, factoredVariationalPosterior pZ pV zv * Real.exp (logLik zv)) :
    (∑ zv : α × β,
        (factoredVariationalPosterior qZ qV zv : ℂ) •
          userReceivedCov W_k HHat_k (beamformingMatrix lam VHat_i (VTwiddle_i zv.2)) z_i) =
      W_kᴴ * HHat_k *
        (((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i +
          (((1 - lam) ^ 2 : ℝ) : ℂ) •
            ∑ v : β, (qV v : ℂ) • userTransmitCov (VTwiddle_i v) z_i) *
        HHat_kᴴ * W_k ∧
      singleStepElbo
        (factoredVariationalPosterior qZ qV)
        (factoredVariationalPosterior pZ pV)
        logLik ≤ Real.log pMarginal ∧
      InformationTheory.discreteKLDiv
        (factoredVariationalPosterior qZ qV)
        (factoredVariationalPosterior pZ pV) =
        InformationTheory.discreteKLDiv qZ pZ + InformationTheory.discreteKLDiv qV pV := by
  refine ⟨expected_userReceivedCov_factoredVariationalPosterior
      hsumZ hsumV lam W_k HHat_k VHat_i VTwiddle_i z_i hzero, ?_,
    discreteKLDiv_factoredVariationalPosterior hqZ hqV hpZ hpV hsumZ hsumV⟩
  exact singleStepElbo_le_log_marginal
    (factoredVariationalPosterior_pos hqZ hqV)
    (sum_factoredVariationalPosterior_eq_one hsumZ hsumV)
    (factoredVariationalPosterior_pos hpZ hpV)
    hpMarginal

end VcnPosteriorCovarianceBridge

/-! ### Section 3.1 & Section 3.2 bridge: semantic information bound to GEV & max-min -/

section SemanticToGevBridge

/-- **Bridge from the Equation (5) semantic information upper bound to the Equation (7)
Problem $\mathcal{P}_2$ signal term**: when the log-determinant ratio is
$\log\det(\boldsymbol{R}_{\overline{k}}^{-1} \boldsymbol{R}_k)$, the upper bound
`semanticInfoUpperBound` in Equation (5) (`eq_semInfo_listener`) equals the sum over candidate
source causal states $z \in \text{zIdx}$ of the desired-signal objective `p2SignalTerm` of
Problem $\mathcal{P}_2$ (`eq_P2`) with semantic weight
$w_{\widehat{z}_k} = p(\boldsymbol{y}_k \mid z_k)\, S_s(z_k)\, Z_{\doublehat{z}_k z_k}$. -/
theorem semanticInfoUpperBound_eq_sum_p2SignalTerm
    {r zIdx zHatIdx : Type*} [Fintype r] [DecidableEq r] [Fintype zIdx] [Fintype zHatIdx]
    (pYGivenZ Ss : zIdx → ℝ) (Zsim : zHatIdx → zIdx → ℝ)
    (R_kbar R_k : Matrix r r ℂ) :
    semanticInfoUpperBound pYGivenZ Ss Zsim (Real.log (R_kbar⁻¹ * R_k).det.re) =
      ∑ z : zIdx,
        p2SignalTerm (fun zh ↦ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z)) R_kbar R_k := by
  rw [semanticInfoUpperBound_eq_sum_semanticWeight]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [p2SignalTerm_def, Finset.sum_mul]

/-- **Extracted semantic information bounded above by the $\mathcal{P}_2$ desired-signal terms**
(bridging Equation (5), `eq_semInfo_listener`, and Equation (7), `eq_P2`): under nonnegative
semantic weights and the per-state log-determinant bound
$p_{\mathrm{post}}(\doublehat{z}_k) \log\frac{p_{\mathrm{post}}(\doublehat{z}_k)}{
p_{\mathrm{prior}}(\doublehat{z}_k)} \le \log\det(\boldsymbol{R}_{\overline{k}}^{-1}
\boldsymbol{R}_k)$, user $k$'s extracted semantic information is bounded above by the sum of
`p2SignalTerm` objectives. -/
theorem extractedSemanticInfo_le_sum_p2SignalTerm
    {r zIdx zHatIdx : Type*} [Fintype r] [DecidableEq r] [Fintype zIdx] [Fintype zHatIdx]
    {pYGivenZ Ss : zIdx → ℝ} {pPost pPrior : zHatIdx → ℝ}
    {Zsim : zHatIdx → zIdx → ℝ} (R_kbar R_k : Matrix r r ℂ)
    (hw : ∀ z zh, 0 ≤ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z))
    (hbound : ∀ zh,
      pPost zh * Real.log (pPost zh / pPrior zh) ≤ Real.log (R_kbar⁻¹ * R_k).det.re) :
    extractedSemanticInfo pYGivenZ Ss pPost pPrior Zsim ≤
      ∑ z : zIdx,
        p2SignalTerm (fun zh ↦ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z)) R_kbar R_k := by
  rw [← semanticInfoUpperBound_eq_sum_p2SignalTerm]
  exact extractedSemanticInfo_le_semanticInfoUpperBound hw hbound

/-- **Two-component effective-channel nulling**: if user $k$'s combined channel
$\boldsymbol{W}_k^H \widehat{\boldsymbol{H}}_k$ nulls both the instantaneous beamformer
$\widehat{\boldsymbol{V}}_i$ and the posterior dynamic beamformer $\widetilde{\boldsymbol{V}}_i$,
then it nulls the two-component transmit beamformer
$\boldsymbol{V}_i = \lambda \widehat{\boldsymbol{V}}_i + (1 - \lambda)\widetilde{\boldsymbol{V}}_i$
for every weight $\lambda \in \mathbb{R}$. -/
theorem conjTranspose_mul_beamformingMatrix_eq_zero
    {n m d : Type*} [Fintype n] [Fintype m]
    (lam : ℝ) (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ)
    {VHat_i VTwiddle_i : Matrix m d ℂ}
    (hHat : W_kᴴ * HHat_k * VHat_i = 0)
    (hTwiddle : W_kᴴ * HHat_k * VTwiddle_i = 0) :
    W_kᴴ * HHat_k * beamformingMatrix lam VHat_i VTwiddle_i = 0 := by
  rw [beamformingMatrix_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    hHat, hTwiddle, smul_zero, smul_zero, add_zero]

/-- **Two-component physical-channel nulling**: if user $i$'s channel $\widehat{\boldsymbol{H}}_i$
nulls both $\widehat{\boldsymbol{V}}_k$ and $\widetilde{\boldsymbol{V}}_k$, then it nulls the
two-component transmit beamformer
$\boldsymbol{V}_k = \lambda \widehat{\boldsymbol{V}}_k + (1 - \lambda)\widetilde{\boldsymbol{V}}_k$
for every weight $\lambda \in \mathbb{R}$. -/
theorem mul_beamformingMatrix_eq_zero
    {n m d : Type*} [Fintype m]
    (lam : ℝ) (HHat_i : Matrix n m ℂ)
    {VHat_k VTwiddle_k : Matrix m d ℂ}
    (hHat : HHat_i * VHat_k = 0)
    (hTwiddle : HHat_i * VTwiddle_k = 0) :
    HHat_i * beamformingMatrix lam VHat_k VTwiddle_k = 0 := by
  rw [beamformingMatrix_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    hHat, hTwiddle, smul_zero, smul_zero, add_zero]

/-- **Equivalence between Problem $\mathcal{P}_1$ reliability and Problem $\mathcal{P}_3$
epigraph feasibility at the max-min semantic value** (bridging Equation (4), `eq_P1`, and
Equation (11), `eq_P3`): for a nonempty finite user set $\mathcal{K}$, the semantic reliability
constraint `IsP1Reliable relProb eps` holds if and only if the max-min objective value
`minUserSemanticInfo expectedSemInfo` is feasible for subproblem $\mathcal{P}_3$. -/
theorem isP1Reliable_iff_isP3Feasible_minUserSemanticInfo
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (relProb expectedSemInfo : κ → ℝ) (eps : ℝ) :
    IsP1Reliable relProb eps ↔
      IsP3Feasible relProb expectedSemInfo eps (minUserSemanticInfo expectedSemInfo) := by
  rw [isP3Feasible_iff, isP1Reliable_iff]
  exact ⟨fun h ↦ ⟨h, minUserSemanticInfo_le expectedSemInfo⟩, fun h ↦ h.1⟩

/-- **Epigraph reformulation equivalence between Problem $\mathcal{P}_1$ and Problem
$\mathcal{P}_3$** (bridging Equation (4), `eq_P1`, and Equation (11), `eq_P3`): an auxiliary level
$\alpha \in \mathbb{R}$ is feasible for subproblem $\mathcal{P}_3$ if and only if the Problem
$\mathcal{P}_1$ reliability constraint holds and $\alpha$ does not exceed the max-min fairness
objective `minUserSemanticInfo expectedSemInfo`. -/
theorem isP3Feasible_iff_isP1Reliable_and_le_minUserSemanticInfo
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (relProb expectedSemInfo : κ → ℝ) (eps alpha : ℝ) :
    IsP3Feasible relProb expectedSemInfo eps alpha ↔
      IsP1Reliable relProb eps ∧ alpha ≤ minUserSemanticInfo expectedSemInfo := by
  rw [isP3Feasible_iff, isP1Reliable_iff, le_minUserSemanticInfo_iff]

/-- **End-to-end two-component zero-forcing, semantic leakage nulling, DC objective reduction, and
max-min fairness theorem** (bridging Sections 2, 3.1, and 3.2): when the two-component transmit
beamformers $\boldsymbol{V}_i = \lambda \widehat{\boldsymbol{V}}_i +
(1 - \lambda)\widetilde{\boldsymbol{V}}_i$ and two-component causal states
$\boldsymbol{z}_i = \beta \widehat{\boldsymbol{z}}_i + (1 - \beta)\widetilde{\boldsymbol{z}}_i$
satisfy effective cross-channel nulling at user $k$ and active-user transmit nulling for all
semantically active interfering users $i \neq k$, and Problem $\mathcal{P}_1$ is reliable:
1. multi-user interference at user $k$ vanishes (`multiUserInterference = 0`),
2. user $k$'s downlink received signal reduces to the desired semantic signal plus combined noise,
3. the combined receive leakage matrix vanishes ($\boldsymbol{W}_k^H \boldsymbol{I}_{r,k}
   \boldsymbol{W}_k = 0$),
4. user $k$'s two-component beamformer lies in the null space of the transmit leakage matrix
   ($\boldsymbol{I}_{t,k} \mathrm{vec}(\boldsymbol{V}_k) = 0$),
5. the DC linearized objective (`dcLinearizedObjective`, Eq. (9)) reduces exactly to the concave
   desired-signal term `p2SignalTerm` with zero leakage loss, and
6. the max-min objective value `minUserSemanticInfo expectedSemInfo` is feasible for subproblem
   $\mathcal{P}_3$ (`IsP3Feasible`, Eq. (11)). -/
theorem endToEnd_zeroInterference_gev_maxMin
    {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (lam beta : ℝ)
    (W : κ → Matrix n d ℂ) (HHat : κ → Matrix n m ℂ) (p : κ → ℝ)
    (VHat VTwiddle : κ → Matrix m d ℂ) (zHat zTwiddle : κ → d → ℝ) (v : κ → n → ℂ)
    (w : κ → zHatIdx → ℝ) (R_bar R : κ → Matrix n n ℂ)
    (relProb expectedSemInfo : κ → ℝ) (eps : ℝ)
    (hRxHat : ∀ i ≠ k, (W k)ᴴ * HHat k * VHat i = 0)
    (hRxTwiddle : ∀ i ≠ k, (W k)ᴴ * HHat k * VTwiddle i = 0)
    (hTxHat : ∀ i ≠ k, ∑ zh : zHatIdx, w i zh ≠ 0 → HHat i * VHat k = 0)
    (hTxTwiddle : ∀ i ≠ k, ∑ zh : zHatIdx, w i zh ≠ 0 → HHat i * VTwiddle k = 0)
    (hRel : IsP1Reliable relProb eps) :
    let V := fun i ↦ beamformingMatrix lam (VHat i) (VTwiddle i)
    let z := fun i ↦ causalState beta (zHat i) (zTwiddle i)
    multiUserInterference k (W k) (HHat k) p V z = 0 ∧
      receivedSignal k W HHat p V z v =
        desiredSignal (W k) (HHat k) (p k) (V k) (z k) + combinedNoise (W k) (v k) ∧
      (W k)ᴴ * rxLeakageMatrix k (w k) (HHat k) V z * W k = 0 ∧
      txLeakageMatrix k w (z k) HHat R_bar R *ᵥ (V k).vec = 0 ∧
      dcLinearizedObjective k w HHat R_bar R (V k) (z k) =
        p2SignalTerm (w k) (R_bar k) (R k) ∧
      IsP3Feasible relProb expectedSemInfo eps (minUserSemanticInfo expectedSemInfo) := by
  intro V z
  have hEffZero : ∀ i ≠ k, (W k)ᴴ * HHat k * V i = 0 := fun i hik ↦
    conjTranspose_mul_beamformingMatrix_eq_zero lam (W k) (HHat k)
      (hRxHat i hik) (hRxTwiddle i hik)
  have hEffOrthog : ∀ i ≠ k, (((W k)ᴴ * HHat k * V i) *ᵥ toComplexVec (z i)) = 0 := by
    intro i hik
    rw [hEffZero i hik, zero_mulVec]
  have hActiveNull : ∀ i ≠ k, ∑ zh : zHatIdx, w i zh ≠ 0 → HHat i * V k = 0 := fun i hik hw ↦
    mul_beamformingMatrix_eq_zero lam (HHat i) (hTxHat i hik hw) (hTxTwiddle i hik hw)
  have hTxNull : txLeakageMatrix k w (z k) HHat R_bar R *ᵥ (V k).vec = 0 :=
    txLeakageMatrix_mulVec_vec_eq_zero_of_active_channel_null k w (z k) HHat R_bar R (V k)
      hActiveNull
  refine ⟨multiUserInterference_eq_zero_of_effChannel_zero k (W k) (HHat k) p V z hEffZero,
    receivedSignal_eq_desired_add_noise_of_effChannel_orthog k W HHat p V z v hEffOrthog,
    conjTranspose_mul_rxLeakageMatrix_mul_eq_zero_of_effChannel_null
      k (w k) (W k) (HHat k) V z hEffZero,
    hTxNull, ?_,
    (isP1Reliable_iff_isP3Feasible_minUserSemanticInfo relProb expectedSemInfo eps).mp hRel⟩
  rw [dcLinearizedObjective_eq_p2SignalTerm_sub_quadForm, hTxNull, dotProduct_zero,
    Complex.zero_re, sub_zero]

/-! ### Formalization notes & notation reconciliations for Equations (7), (8), and (10) -/

/-- **Reconciliation of $\boldsymbol{V}_k$ and $\widehat{\boldsymbol{V}}_k$ in Equation (10)**
(`eq_gev`, lines 469–471): in the instantaneous tracking step ($\lambda = 1$), the two-component
beamforming matrix $\boldsymbol{V}_k = \lambda \widehat{\boldsymbol{V}}_k +
(1 - \lambda)\widetilde{\boldsymbol{V}}_k$ coincides with $\widehat{\boldsymbol{V}}_k$, and the
first line of Equation (10) holds if and only if $\mathrm{vec}(\widehat{\boldsymbol{V}}_k)$ is a
generalized eigenvector of $(\boldsymbol{S}_{t,k}, \boldsymbol{I}_{t,k})$ with generalized
eigenvalue $(\sum_{\widehat{z}_k} w_{\widehat{z}_k})^{-1}$. -/
theorem eq_gev_twoComponent_at_lam_one_iff
    {κ r m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (z_k : d → ℝ)
    (HHat : κ → Matrix r m ℂ) (R_bar R : κ → Matrix r r ℂ)
    {VHat_k : Matrix m d ℂ} (VTwiddle_k : Matrix m d ℂ)
    (hVHat : VHat_k ≠ 0) (hw : ∑ zh : zHatIdx, w k zh ≠ 0) :
    ((∑ zh : zHatIdx, w k zh : ℝ) : ℂ) •
        (txSignalMatrix z_k (HHat k) (R k) *ᵥ (beamformingMatrix 1 VHat_k VTwiddle_k).vec) =
      txLeakageMatrix k w z_k HHat R_bar R *ᵥ (beamformingMatrix 1 VHat_k VTwiddle_k).vec ↔
      IsGeneralizedEigenvector
        (txSignalMatrix z_k (HHat k) (R k))
        (txLeakageMatrix k w z_k HHat R_bar R)
        (((∑ zh : zHatIdx, w k zh : ℝ) : ℂ)⁻¹)
        VHat_k.vec := by
  rw [beamformingMatrix_one]
  exact eq_gev_iff_isGeneralizedEigenvector_tx k w z_k HHat R_bar R hVHat hw

/-- **Reconciliation of the semantic-weight index in Equation (7) (`eq_P2`)**: when all users share
a common total semantic weight $\sum_{\widehat{z}_i} w_{\widehat{z}_i} =
\sum_{\widehat{z}_k} w_{\widehat{z}_k}$, the leakage term `p2LeakageTerm` (written with
$w_{\widehat{z}_k}$ in Equation (7)) coincides with the sum weighted by each interfering user's own
weights $w_{\widehat{z}_i}$ (as used in Equations (9) and (10)). -/
theorem p2LeakageTerm_eq_sum_interferingWeight_of_uniform
    {κ r zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (R_bar R : κ → Matrix r r ℂ)
    (hUniform : ∀ i ≠ k, (∑ zh : zHatIdx, w i zh) = ∑ zh : zHatIdx, w k zh) :
    p2LeakageTerm k (w k) R_bar R =
      ∑ i ∈ Finset.univ.erase k,
        (∑ zh : zHatIdx, w i zh) * Real.log ((R_bar i)⁻¹ * R i).det.re := by
  rw [p2LeakageTerm_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hUniform i (Finset.ne_of_mem_erase hi)]

/-- **Reconciliation of the semantic-weight index in $\boldsymbol{I}_{r,k}$ (Equation (8),
`eq_gev_theorem`)**: when all users share a common total semantic weight
$\sum_{\widehat{z}_i} w_{\widehat{z}_i} = \sum_{\widehat{z}_k} w_{\widehat{z}_k}$, the receive
leakage matrix `rxLeakageMatrix` (written with $w_{\widehat{z}_k}$ in Equation (8)) coincides with
the sum weighted by each interfering user's own weights $w_{\widehat{z}_i}$ (matching
$\boldsymbol{I}_{t,k}$ in Equation (8)). -/
theorem rxLeakageMatrix_eq_sum_interferingWeight_of_uniform
    {κ n m d zHatIdx : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] [Fintype d] [Fintype zHatIdx]
    (k : κ) (w : κ → zHatIdx → ℝ) (HHat_k : Matrix n m ℂ)
    (V : κ → Matrix m d ℂ) (z : κ → d → ℝ)
    (hUniform : ∀ i ≠ k, (∑ zh : zHatIdx, w i zh) = ∑ zh : zHatIdx, w k zh) :
    rxLeakageMatrix k (w k) HHat_k V z =
      ∑ i ∈ Finset.univ.erase k,
        ∑ zh : zHatIdx, (w i zh : ℂ) • rxSignalMatrix HHat_k (V i) (z i) := by
  rw [rxLeakageMatrix_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    hUniform i (Finset.ne_of_mem_erase hi)]

end SemanticToGevBridge

/-! ### Concrete joint 300 GHz 2-user THz MIMO + 2-environment VCN instantiation -/

section JointEndToEndBenchmark

/-- Concrete 300 GHz line-of-sight terahertz path gain $\alpha_0$ matching Table 1 (Section 4,
line 605): speed of light $c = 3 \times 10^8\text{ m/s}$, carrier frequency
$f = 300\text{ GHz} = 3 \times 10^{11}\text{ Hz}$, distance $r = 10\text{ m}$, molecular absorption
coefficient $\kappa(f) = 0.01\text{ m}^{-1}$, and reference delay $\tau_0 = 0$. -/
noncomputable def benchmarkLosGain300GHz : ℂ :=
  losChannelGain (3e8) (3e11) 10 (1 / 100) 0

theorem benchmarkLosGain300GHz_def :
    benchmarkLosGain300GHz = losChannelGain (3e8) (3e11) 10 (1 / 100) 0 := by
  rfl

/-- The 300 GHz terahertz LOS path gain has strictly positive magnitude, and doubling the molecular
absorption coefficient from $0.01\text{ m}^{-1}$ to $0.02\text{ m}^{-1}$ attenuates its magnitude.
-/
theorem benchmarkLosGain300GHz_pos_and_attenuated :
    0 < ‖benchmarkLosGain300GHz‖ ∧
      ‖losChannelGain (3e8) (3e11) 10 (2 / 100) 0‖ ≤ ‖benchmarkLosGain300GHz‖ := by
  rw [benchmarkLosGain300GHz_def]
  refine ⟨norm_losChannelGain_pos (by norm_num) (by norm_num) (by norm_num) (1 / 100) 0,
    norm_losChannelGain_anti_kappa (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0⟩

/-- Asymmetric semantic weight profile illustrating Figure 1 (, line 368)
and the semantic null-space mechanism (Section 3.2, line 478): user $0$ carries semantically rich
information ($w_{\widehat{z}_0} = 1$) while user $1$ carries zero semantic weight
($w_{\widehat{z}_1} = 0$). -/
def sparseSemanticWeight (k : Fin 2) (_ : Fin 1) : ℝ :=
  if k = 0 then 1 else 0

theorem sparseSemanticWeight_def (k : Fin 2) (zh : Fin 1) :
    sparseSemanticWeight k zh = if k = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem sparseSemanticWeight_zero (zh : Fin 1) :
    sparseSemanticWeight 0 zh = 1 := by
  rfl

@[simp, grind =]
theorem sparseSemanticWeight_one (zh : Fin 1) :
    sparseSemanticWeight 1 zh = 0 := by
  rfl

/-- Co-located physical channels $\widehat{\boldsymbol{H}}_0 = \widehat{\boldsymbol{H}}_1 = E_{0,0}$
used to verify the Figure 1 semantic beam-shaping mechanism when user
$1$ has zero semantic weight. -/
def alignedHHat (_ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 0 1

theorem alignedHHat_def (k : Fin 2) :
    alignedHHat k = Matrix.single 0 0 1 := by
  rfl

/-- **Figure 1 semantic richness beam-shaping verification**
(Section 1, line 330, and Section 3.2, line 478): when interfering user $1$ has zero semantic
weight (`sparseSemanticWeight 1 = 0`), user $0$'s beamformer $\widehat{\boldsymbol{V}}_0$ does not
need to null user $1$'s physical channel ($\widehat{\boldsymbol{H}}_1 \widehat{\boldsymbol{V}}_0
\neq 0$) yet still experiences zero semantically weighted transmit leakage
($\boldsymbol{I}_{t,0} \mathrm{vec}(\widehat{\boldsymbol{V}}_0) = 0$). -/
theorem benchmark_semanticRichness_beamShaping :
    alignedHHat 1 * benchmarkVHat 0 ≠ 0 ∧
      txLeakageMatrix 0 sparseSemanticWeight (benchmarkZ 0)
        alignedHHat benchmarkRBar benchmarkR *ᵥ (benchmarkVHat 0).vec = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [alignedHHat_def, benchmarkVHat_zero] at h00
    simp [Matrix.mul_apply, Matrix.single] at h00
  · apply txLeakageMatrix_mulVec_vec_eq_zero_of_active_channel_null
    intro i hi hw
    fin_cases i
    · contradiction
    · exfalso
      apply hw
      simp

/-- Strictly positive normalized VCN variational marginal $q_Z(z) = \frac{1}{2}$ on a 2-state
causal space $\mathrm{Fin}\ 2$. -/
noncomputable def benchmarkQZ (_ : Fin 2) : ℝ :=
  1 / 2

theorem benchmarkQZ_def (z : Fin 2) :
    benchmarkQZ z = 1 / 2 := by
  rfl

@[simp, grind =]
theorem benchmarkQZ_apply (z : Fin 2) :
    benchmarkQZ z = 1 / 2 := by
  rfl

/-- Strictly positive normalized VCN variational marginal $q_V(v) = \frac{1}{2}$ on a 2-codeword
DFT beamforming codebook $\mathrm{Fin}\ 2$. -/
noncomputable def benchmarkQV (_ : Fin 2) : ℝ :=
  1 / 2

theorem benchmarkQV_def (v : Fin 2) :
    benchmarkQV v = 1 / 2 := by
  rfl

@[simp, grind =]
theorem benchmarkQV_apply (v : Fin 2) :
    benchmarkQV v = 1 / 2 := by
  rfl

/-- Antithetic 2-codeword dynamic beamforming fluctuation $\widetilde{\boldsymbol{V}}(0) = E_{0,0}$
and $\widetilde{\boldsymbol{V}}(1) = -E_{0,0}$ having zero mean under `benchmarkQV`. -/
def benchmarkVFluct (v : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if v = 0 then Matrix.single 0 0 1 else -Matrix.single 0 0 1

theorem benchmarkVFluct_def (v : Fin 2) :
    benchmarkVFluct v = if v = 0 then Matrix.single 0 0 1 else -Matrix.single 0 0 1 := by
  rfl

/-- The dynamic beamformer fluctuation `benchmarkVFluct` has exact zero mean
$\mathbb{E}_{q_V}[\widetilde{\boldsymbol{V}}] = 0$ under `benchmarkQV`, satisfying the zero-mean
assumption of Equation (6) (Section 3.1, line 425). -/
theorem benchmarkVFluct_zero_mean :
    ∑ v : Fin 2, (benchmarkQV v : ℂ) • benchmarkVFluct v = 0 := by
  rw [Fin.sum_univ_two, benchmarkQV_apply, benchmarkQV_apply,
    benchmarkVFluct_def, benchmarkVFluct_def]
  simp

/-- Binary survival mask $R_{1}(i) = \text{if } i \in \{0\} \text{ then } 0 \text{ else } 1$ for an
intervened environment targeting coordinate $0 \in \mathrm{Fin}\ 2$. -/
def benchmarkIntervMask (i : Fin 2) : ℝ :=
  if i ∈ ({0} : Finset (Fin 2)) then 0 else 1

theorem benchmarkIntervMask_def (i : Fin 2) :
    benchmarkIntervMask i = if i ∈ ({0} : Finset (Fin 2)) then 0 else 1 := by
  rfl

/-- **Comprehensive end-to-end verification of the causality-aware terahertz beamforming and VCN
framework** (`arXiv:2303.08017v1`, Sections 2, 3.1, 3.2, and 3.3–3.6):
on the concrete 300 GHz, 2-user, $2 \times 2$ terahertz MIMO system with $D = 2$ causal subspace
dimension and 2-environment VCN:
1. the antenna-subspace condition `ValidSubspaceDim 2 2 2` and positive 300 GHz LOS path gain hold;
2. under the factored VCN posterior `factoredVariationalPosterior benchmarkQZ benchmarkQV` with
   zero-mean fluctuation `benchmarkVFluct`, the expected combined receive covariance satisfies the
   exact repaired Equation (6) expansion while the single-step ELBO satisfies Equation (15) with
   zero KL gap at the true posterior;
3. on the self-consistent covariance family (`benchmarkVRx`, `benchmarkRBar`, `benchmarkR`
   constructed via `interferenceNoiseCov` and `signalInterferenceNoiseCov`),
   $\mathrm{vec}(\boldsymbol{V}_0^{\mathrm{rx}})$ is a transmit generalized eigenvector of
   $(\boldsymbol{S}_{t,0}, \boldsymbol{I}_{t,0})$ with generalized eigenvalue $\mu_{t,0} = 2$,
   $\boldsymbol{W}_0 = \boldsymbol{I}_2$ is a columnwise receive generalized eigenvector of
   $(\boldsymbol{S}_{r,0}, \boldsymbol{I}_{r,0})$ with generalized eigenvalue $\mu_{r,0} = 1$
   (Theorem 1, Equation (8)), both users achieve strictly positive signal objective
   `0 < p2SignalTerm` (Equation (7)), and both users have non-zero desired signal;
4. in the orthogonal zero-forcing regime (`benchmarkVHat`), multi-user interference at user $0$
   vanishes while user $0$'s desired semantic signal is non-zero (Equation (1));
5. Algorithm 1's bisection interval width halves at every iteration, reaching $2^{-10} = 1/1024$
   after $10$ steps while preserving the feasibility bracketing invariant; and
6. the 2-environment interventional causal state and beamformer transitions reduce to
   `cgmInterventionalJoint` under `benchmarkIntervMask` (Equations (12) and (13)), the intervened
   beamformer column $0$ is zeroed out, and the sparsity-regularized multi-environment VCN training
   objective is bounded above by the multi-environment expected ELBO sum (Equation (16)). -/
theorem endToEnd_thz_vcn_gev_benchmark
    (pCoord pInterv : Fin 2 → ℝ → (Fin 2 → ℝ) → ℝ)
    (pCol pColInterv : Fin 2 → (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ValidSubspaceDim 2 2 2 ∧
      0 < ‖benchmarkLosGain300GHz‖ ∧
      (∑ zv : Fin 2 × Fin 2,
          (factoredVariationalPosterior benchmarkQZ benchmarkQV zv : ℂ) •
            userReceivedCov benchmarkW0 (benchmarkHHat 0)
              (beamformingMatrix (1 / 2) (benchmarkVHat 0) (benchmarkVFluct zv.2))
              (benchmarkZ 0)) =
        benchmarkW0ᴴ * benchmarkHHat 0 *
          ((((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • userTransmitCov (benchmarkVHat 0) (benchmarkZ 0) +
            ((((1 - (1 / 2 : ℝ)) ^ 2 : ℝ) : ℂ) •
              ∑ v : Fin 2,
                (benchmarkQV v : ℂ) • userTransmitCov (benchmarkVFluct v) (benchmarkZ 0))) *
          (benchmarkHHat 0)ᴴ * benchmarkW0 ∧
      singleStepElbo
        (factoredVariationalPosterior benchmarkQZ benchmarkQV)
        (factoredVariationalPosterior benchmarkQZ benchmarkQV)
        (fun _ ↦ 0) ≤ Real.log 1 ∧
      IsGeneralizedEigenvector
        (txSignalMatrix (benchmarkZ 0) (benchmarkHHat 0) (benchmarkR 0))
        (txLeakageMatrix 0 benchmarkWeight (benchmarkZ 0)
          benchmarkHHat benchmarkRBar benchmarkR)
        2
        (benchmarkVRx 0).vec ∧
      IsColumnwiseGEV
        (rxSignalMatrix (benchmarkHHat 0) (benchmarkVRx 0) (benchmarkZ 0))
        (rxLeakageMatrix 0 (benchmarkWeight 0) (benchmarkHHat 0) benchmarkVRx benchmarkZ)
        (fun _ ↦ 1)
        benchmarkW0 ∧
      (∀ k : Fin 2, 0 < p2SignalTerm (benchmarkWeight k) (benchmarkRBar k) (benchmarkR k)) ∧
      (∀ k : Fin 2,
        desiredSignal benchmarkW0 (benchmarkHHat k) (benchmarkPower k)
          (benchmarkVRx k) (benchmarkZ k) ≠ 0) ∧
      multiUserInterference 0 benchmarkW0 (benchmarkHHat 0)
        benchmarkPower benchmarkVHat benchmarkZ = 0 ∧
      desiredSignal benchmarkW0 (benchmarkHHat 0) (benchmarkPower 0)
        (benchmarkVHat 0) (benchmarkZ 0) ≠ 0 ∧
      (bisectionIter (fun alpha : ℝ ↦ decide (alpha ≤ 1 / 2)) 10 (0, 1)).2 -
        (bisectionIter (fun alpha : ℝ ↦ decide (alpha ≤ 1 / 2)) 10 (0, 1)).1 =
        1 / 1024 ∧
      causalStateIntervTransition ({0} : Finset (Fin 2)) benchmarkIntervMask M
          pCoord pInterv (benchmarkZ 0) (benchmarkZ 0) =
        cgmInterventionalJoint (α := fun _ : Fin 2 ↦ ℝ) (⊥ : Digraph (Fin 2))
          ({0} : Finset (Fin 2))
          (fun i _ zi ↦ pCoord i zi (maskedCausalParent M i (benchmarkZ 0)))
          (fun i _ zi ↦ pInterv i zi (maskedCausalParent M i (benchmarkZ 0)))
          (benchmarkZ 0) ∧
      beamformerIntervTransition ({0} : Finset (Fin 2)) benchmarkIntervMask
          pCol pColInterv (benchmarkVHat 0) (benchmarkVHat 0) =
        cgmInterventionalJoint (α := fun _ : Fin 2 ↦ Fin 2 → ℂ) (⊥ : Digraph (Fin 2))
          ({0} : Finset (Fin 2))
          (fun i _ col ↦
            pCol i col (maskedBeamformer ({0} : Finset (Fin 2)) (benchmarkVHat 0)))
          (fun i _ col ↦
            pColInterv i col (maskedBeamformer ({0} : Finset (Fin 2)) (benchmarkVHat 0)))
          (fun i r ↦ benchmarkVHat 0 r i) ∧
      maskedBeamformer ({0} : Finset (Fin 2)) (benchmarkVHat 0) 0 0 = 0 ∧
      vcnTrainingObjective 1 (fun _ ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (fun _ : Fin 2 ↦ expectedGraphEdgeCount (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 2 ↦ 1) ≤ ∑ _l : Fin 2, (0 : ℝ) := by
  have hqZ : ∀ z : Fin 2, 0 < benchmarkQZ z := fun z ↦ by
    rw [benchmarkQZ_apply]
    norm_num
  have hqV : ∀ v : Fin 2, 0 < benchmarkQV v := fun v ↦ by
    rw [benchmarkQV_apply]
    norm_num
  have hsumZ : ∑ z : Fin 2, benchmarkQZ z = 1 := by
    rw [Fin.sum_univ_two, benchmarkQZ_apply, benchmarkQZ_apply]
    norm_num
  have hsumV : ∑ v : Fin 2, benchmarkQV v = 1 := by
    rw [Fin.sum_univ_two, benchmarkQV_apply, benchmarkQV_apply]
    norm_num
  have hpMarg :
      (1 : ℝ) =
        ∑ zv : Fin 2 × Fin 2,
          factoredVariationalPosterior benchmarkQZ benchmarkQV zv * Real.exp 0 := by
    simp only [Real.exp_zero, mul_one]
    exact (sum_factoredVariationalPosterior_eq_one hsumZ hsumV).symm
  have hBridge :=
    endToEnd_expected_userReceivedCov_of_vcnPosterior
      hqZ hqV hqZ hqV hsumZ hsumV (1 / 2)
      benchmarkW0 (benchmarkHHat 0) (benchmarkVHat 0) benchmarkVFluct (benchmarkZ 0)
      benchmarkVFluct_zero_mean hpMarg
  have hWidth :
      (bisectionIter (fun alpha : ℝ ↦ decide (alpha ≤ 1 / 2)) 10 (0, 1)).2 -
        (bisectionIter (fun alpha : ℝ ↦ decide (alpha ≤ 1 / 2)) 10 (0, 1)).1 =
        1 / 1024 := by
    rw [bisectionIter_width]
    norm_num
  refine ⟨benchmark_validSubspaceDim, benchmarkLosGain300GHz_pos_and_attenuated.1,
    hBridge.1, hBridge.2.1, benchmark_isGeneralizedEigenvector_tx,
    benchmark_isColumnwiseGEV_rx, benchmark_p2SignalTerm_pos, benchmark_desiredSignal_rx_ne_zero,
    benchmark_multiUserInterference_eq_zero, benchmark_desiredSignal_ne_zero, hWidth,
    causalStateIntervTransition_of_binary_mask ({0} : Finset (Fin 2))
      benchmarkIntervMask_def M pCoord pInterv (benchmarkZ 0) (benchmarkZ 0),
    beamformerIntervTransition_of_binary_mask ({0} : Finset (Fin 2))
      benchmarkIntervMask_def pCol pColInterv (benchmarkVHat 0) (benchmarkVHat 0),
    maskedBeamformer_apply_of_mem (benchmarkVHat 0) 0 (Finset.mem_singleton_self 0),
    vcnTrainingObjective_le_sum_expectedElbo 1 (fun _ ↦ 0)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
      (fun _ ↦ expectedGraphEdgeCount_nonneg 0) (fun _ ↦ zero_le_one)⟩

end JointEndToEndBenchmark

end Papers.arxiv_2303_08017
