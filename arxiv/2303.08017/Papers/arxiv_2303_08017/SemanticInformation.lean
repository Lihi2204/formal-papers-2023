module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Real
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2303_08017.SystemModel
public import Papers.arxiv_2303_08017.MatrixLogDet

/-!
# Problem Formulation and Semantic Information Measure

This module formalizes Section 3 (Problem Formulation) and Section 3.1 (Semantic Information
Measure, Equations (4), (5), and (6)) of C. K. Thomas and W. Saad, *"Reliable Beamforming at
Terahertz Bands: Are Causal Representations the Way Forward?"* (`arXiv:2303.08017v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_08017.semanticStateDistortion`,
  `Papers.arxiv_2303_08017.semanticInfoDistortion`,
  `Papers.arxiv_2303_08017.semanticMessageSpace`: Euclidean causal state distortion
  $\|\boldsymbol{z}_k - \doublehat{\boldsymbol{z}}_k\|^2$, scalar semantic information error
  $|S - \widehat{S}|^2$, and the $\delta$-threshold semantic message space.
- `Papers.arxiv_2303_08017.semanticReliabilityLe`,
  `Papers.arxiv_2303_08017.semanticReliabilityLt`,
  `Papers.arxiv_2303_08017.IsP1Reliable`,
  `Papers.arxiv_2303_08017.minUserSemanticInfo`: measure-theoretic semantic reliability
  probabilities, the outage constraint $p(E < \delta) \ge 1 - \epsilon$, and the max-min fairness
  objective of Problem $\mathcal{P}_1$ (`eq_P1`, Eq. (4)).
- `Papers.arxiv_2303_08017.extractedSemanticInfo`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_of_similarity_one_eq_discreteKLDiv`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_nonneg_of_similarity_one`,
  `Papers.arxiv_2303_08017.semanticInfoUpperBound`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_le_semanticInfoUpperBound`,
  `Papers.arxiv_2303_08017.expected_semanticInfoUpperBound_le`,
  `Papers.arxiv_2303_08017.expected_extractedSemanticInfo_le_upperBound`,
  `Papers.arxiv_2303_08017.expected_extractedSemanticInfo_le_upperBound_witness`:
  the receiver's extracted semantic information (`eq_semInfo_listener`, Eq. (5)), its link to
  canonical `InformationTheory.discreteKLDiv` and nonnegativity under unit similarity, the
  pointwise and complex Hermitian matrix Jensen expectation upper bounds `(a)` in Equation (5),
  and a concrete $2 \times 2$ non-vacuity witness.
- `Papers.arxiv_2303_08017.userTransmitCov`, `Papers.arxiv_2303_08017.userReceivedCov`,
  `Papers.arxiv_2303_08017.interferenceNoiseCov`,
  `Papers.arxiv_2303_08017.signalInterferenceNoiseCov`,
  `Papers.arxiv_2303_08017.posSemidef_userTransmitCov`,
  `Papers.arxiv_2303_08017.posSemidef_userReceivedCov`,
  `Papers.arxiv_2303_08017.posDef_interferenceNoiseCov`,
  `Papers.arxiv_2303_08017.posDef_signalInterferenceNoiseCov`: single-user transmit/receive
  covariances, $\boldsymbol{R}_{\overline{k}}$, $\boldsymbol{R}_k$, and their canonical
  `Matrix.PosSemidef` and `Matrix.PosDef` properties.
- `Papers.arxiv_2303_08017.userTransmitCov_beamformingMatrix`,
  `Papers.arxiv_2303_08017.expected_userTransmitCov_of_zero_mean`,
  `Papers.arxiv_2303_08017.expected_userReceivedCov_of_zero_mean`,
  `Papers.arxiv_2303_08017.printedEqExpRHS`,
  `Papers.arxiv_2303_08017.printedEqExp_ne_expected_userReceivedCov`,
  `Papers.arxiv_2303_08017.printedEqExp_no_remainder_exists`: the exact second-moment
  expansion under zero-mean posterior fluctuation (`eq_Exp`, Eq. (6)), a counterexample to the
  swapped coefficients in the printed formula, and a proof that no remainder matrix
  $f(\widehat{\boldsymbol{V}}_i)$ can repair the printed formula across zero-mean posteriors.

## Source correspondence

- Section 3, lines 376–383 ↔ `Papers.arxiv_2303_08017.semanticStateDistortion`,
  `Papers.arxiv_2303_08017.semanticInfoDistortion`,
  `Papers.arxiv_2303_08017.semanticMessageSpace`,
  `Papers.arxiv_2303_08017.semanticReliabilityLe`
- Equation (4),  (lines 384–392) ↔ `Papers.arxiv_2303_08017.semanticReliabilityLt`,
  `Papers.arxiv_2303_08017.IsP1Reliable`, `Papers.arxiv_2303_08017.minUserSemanticInfo`
- Equation (5),  (lines 406–416) ↔
  `Papers.arxiv_2303_08017.extractedSemanticInfo`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_of_similarity_one_eq_discreteKLDiv`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_nonneg_of_similarity_one`,
  `Papers.arxiv_2303_08017.semanticInfoUpperBound`,
  `Papers.arxiv_2303_08017.extractedSemanticInfo_le_semanticInfoUpperBound`,
  `Papers.arxiv_2303_08017.expected_semanticInfoUpperBound_le`,
  `Papers.arxiv_2303_08017.expected_extractedSemanticInfo_le_upperBound`,
  `Papers.arxiv_2303_08017.expected_extractedSemanticInfo_le_upperBound_witness`
- Section 3.1, line 416 ↔ `Papers.arxiv_2303_08017.userTransmitCov`,
  `Papers.arxiv_2303_08017.userReceivedCov`,
  `Papers.arxiv_2303_08017.interferenceNoiseCov`,
  `Papers.arxiv_2303_08017.signalInterferenceNoiseCov`,
  `Papers.arxiv_2303_08017.posSemidef_userTransmitCov`,
  `Papers.arxiv_2303_08017.posSemidef_userReceivedCov`,
  `Papers.arxiv_2303_08017.posDef_interferenceNoiseCov`,
  `Papers.arxiv_2303_08017.posDef_signalInterferenceNoiseCov`
- Equation (6),  (lines 418–425) ↔
  `Papers.arxiv_2303_08017.userTransmitCov_beamformingMatrix`,
  `Papers.arxiv_2303_08017.expected_userTransmitCov_of_zero_mean`,
  `Papers.arxiv_2303_08017.expected_userReceivedCov_of_zero_mean`,
  `Papers.arxiv_2303_08017.printedEqExpRHS`,
  `Papers.arxiv_2303_08017.printedEqExp_ne_expected_userReceivedCov`,
  `Papers.arxiv_2303_08017.printedEqExp_no_remainder_exists`

## Formalization notes

- **Equation (6) (, lines 420–422)**: Under $\boldsymbol{V}_i = \lambda
  \widehat{\boldsymbol{V}}_i + (1 - \lambda)\widetilde{\boldsymbol{V}}_i$ with
  $\mathbb{E}_q[\widetilde{\boldsymbol{V}}_i] = 0$, the exact expected receive covariance is
  $\boldsymbol{W}_k^H \widehat{\boldsymbol{H}}_k (\lambda^2 \widehat{\boldsymbol{V}}_i
  \boldsymbol{z}_i \boldsymbol{z}_i^T \widehat{\boldsymbol{V}}_i^H + (1 - \lambda)^2
  \mathbb{E}_q[\widetilde{\boldsymbol{V}}_i \boldsymbol{z}_i \boldsymbol{z}_i^T
  \widetilde{\boldsymbol{V}}_i^H]) \widehat{\boldsymbol{H}}_k^H \boldsymbol{W}_k$
  (`Papers.arxiv_2303_08017.expected_userTransmitCov_of_zero_mean`,
  `Papers.arxiv_2303_08017.expected_userReceivedCov_of_zero_mean`). Printed Eq. (6) swaps
  $\lambda^2$ and $(1 - \lambda)^2$ and adds an extra trace term and remainder
  $f(\widehat{\boldsymbol{V}}_i)$; for $M = N = D = 1$, $\lambda = 1$,
  $\widetilde{\boldsymbol{V}}_i = 0$, $\widehat{\boldsymbol{V}}_i = \widehat{\boldsymbol{H}}_k =
  \boldsymbol{W}_k = 1$, $\boldsymbol{z}_i = 1$, $f = 0$, the printed RHS is $0 \neq 1$
  (`Papers.arxiv_2303_08017.printedEqExp_ne_expected_userReceivedCov`), and no choice of
  $f(\widehat{\boldsymbol{V}}_i)$ reconciles the printed RHS with the true expected receive
  covariance across both point-mass and antithetic zero-mean posteriors
  (`Papers.arxiv_2303_08017.printedEqExp_no_remainder_exists`).
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix MeasureTheory
open scoped ComplexOrder

/-! ### Semantic distortion measures and semantic message space -/

section SemanticDistortionAndSpace

variable {d : Type*} [Fintype d]

/-- The semantic state distortion
$E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k) = \|\boldsymbol{z}_k -
\doublehat{\boldsymbol{z}}_k\|^2 = \sum_{i} (z_{k,i} - \doublehat{z}_{k,i})^2$. -/
def semanticStateDistortion (z zHatHat : d → ℝ) : ℝ :=
  ∑ i : d, (z i - zHatHat i) ^ 2

theorem semanticStateDistortion_def (z zHatHat : d → ℝ) :
    semanticStateDistortion z zHatHat = ∑ i : d, (z i - zHatHat i) ^ 2 := by
  rfl

@[simp, grind =]
theorem semanticStateDistortion_self (z : d → ℝ) :
    semanticStateDistortion z z = 0 := by
  simp [semanticStateDistortion_def]

/-- The semantic state distortion $E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k)$ is
nonnegative. -/
theorem semanticStateDistortion_nonneg (z zHatHat : d → ℝ) :
    0 ≤ semanticStateDistortion z zHatHat :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i - zHatHat i)

/-- The semantic state distortion $E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k)$ is symmetric
in its arguments. -/
theorem semanticStateDistortion_comm (z zHatHat : d → ℝ) :
    semanticStateDistortion z zHatHat = semanticStateDistortion zHatHat z := by
  rw [semanticStateDistortion_def, semanticStateDistortion_def]
  exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (z i) (zHatHat i)

@[simp, grind =]
theorem semanticStateDistortion_eq_zero_iff {z zHatHat : d → ℝ} :
    semanticStateDistortion z zHatHat = 0 ↔ z = zHatHat := by
  rw [semanticStateDistortion_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (z i - zHatHat i))]
  simp [funext_iff, sub_eq_zero]

/-- The semantic state distortion coincides with the real trace of the causal outer product matrix
of the state error $\boldsymbol{z}_k - \doublehat{\boldsymbol{z}}_k$. -/
theorem semanticStateDistortion_eq_trace_causalOuterMatrix_sub (z zHatHat : d → ℝ) :
    ((causalOuterMatrix (z - zHatHat)).trace).re = semanticStateDistortion z zHatHat := by
  rw [trace_causalOuterMatrix, semanticStateDistortion_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The scalar semantic information distortion
$E(S, \widehat{S}) = |S - \widehat{S}|^2 = (S - \widehat{S})^2$. -/
def semanticInfoDistortion (S SHat : ℝ) : ℝ :=
  (S - SHat) ^ 2

theorem semanticInfoDistortion_def (S SHat : ℝ) :
    semanticInfoDistortion S SHat = (S - SHat) ^ 2 := by
  rfl

@[simp, grind =]
theorem semanticInfoDistortion_self (S : ℝ) :
    semanticInfoDistortion S S = 0 := by
  simp [semanticInfoDistortion_def]

/-- The semantic information distortion $E(S, \widehat{S})$ is nonnegative. -/
theorem semanticInfoDistortion_nonneg (S SHat : ℝ) :
    0 ≤ semanticInfoDistortion S SHat :=
  sq_nonneg (S - SHat)

/-- The semantic information distortion $E(S, \widehat{S})$ is symmetric. -/
theorem semanticInfoDistortion_comm (S SHat : ℝ) :
    semanticInfoDistortion S SHat = semanticInfoDistortion SHat S := by
  rw [semanticInfoDistortion_def, semanticInfoDistortion_def, sub_sq_comm]

@[simp, grind =]
theorem semanticInfoDistortion_eq_zero_iff {S SHat : ℝ} :
    semanticInfoDistortion S SHat = 0 ↔ S = SHat := by
  rw [semanticInfoDistortion_def, sq_eq_zero_iff, sub_eq_zero]

/-- The semantic message space corresponding to $\boldsymbol{z}_k \in \mathbb{R}^D$ at Euclidean
threshold $\delta \in \mathbb{R}$:
$\{\doublehat{\boldsymbol{z}}_k \mid E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k) \le \delta
\wedge E(S(\boldsymbol{z}_k), \widehat{S}(\doublehat{\boldsymbol{z}}_k)) = 0\}$. -/
def semanticMessageSpace
    (z_k : d → ℝ) (delta : ℝ) (S : (d → ℝ) → ℝ) (SHat : (d → ℝ) → ℝ) : Set (d → ℝ) :=
  {zHatHat | semanticStateDistortion z_k zHatHat ≤ delta ∧
    semanticInfoDistortion (S z_k) (SHat zHatHat) = 0}

theorem semanticMessageSpace_def
    (z_k : d → ℝ) (delta : ℝ) (S : (d → ℝ) → ℝ) (SHat : (d → ℝ) → ℝ) :
    semanticMessageSpace z_k delta S SHat =
      {zHatHat | semanticStateDistortion z_k zHatHat ≤ delta ∧
        semanticInfoDistortion (S z_k) (SHat zHatHat) = 0} := by
  rfl

@[simp, grind =]
theorem mem_semanticMessageSpace_iff
    {z_k zHatHat : d → ℝ} {delta : ℝ} {S : (d → ℝ) → ℝ} {SHat : (d → ℝ) → ℝ} :
    zHatHat ∈ semanticMessageSpace z_k delta S SHat ↔
      semanticStateDistortion z_k zHatHat ≤ delta ∧ S z_k = SHat zHatHat := by
  simp [semanticMessageSpace_def]

/-- When $\delta \ge 0$ and $\widehat{S}(\boldsymbol{z}_k) = S(\boldsymbol{z}_k)$, the transmitted
state $\boldsymbol{z}_k$ belongs to its own semantic message space. -/
theorem self_mem_semanticMessageSpace
    {z_k : d → ℝ} {delta : ℝ} {S : (d → ℝ) → ℝ} {SHat : (d → ℝ) → ℝ}
    (hdelta : 0 ≤ delta) (hS : SHat z_k = S z_k) :
    z_k ∈ semanticMessageSpace z_k delta S SHat := by
  simp [hdelta, hS]

/-- Expanding the Euclidean threshold $\delta_1 \le \delta_2$ monotonically enlarges the semantic
message space. -/
theorem semanticMessageSpace_mono
    {z_k : d → ℝ} {delta₁ delta₂ : ℝ} (hdelta : delta₁ ≤ delta₂)
    (S : (d → ℝ) → ℝ) (SHat : (d → ℝ) → ℝ) :
    semanticMessageSpace z_k delta₁ S SHat ⊆ semanticMessageSpace z_k delta₂ S SHat := by
  intro zHatHat hz
  rw [mem_semanticMessageSpace_iff] at hz ⊢
  exact ⟨hz.1.trans hdelta, hz.2⟩

end SemanticDistortionAndSpace

/-! ### Semantic reliability and max-min problem formulation -/

section SemanticReliabilityAndP1

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]

/-- The non-strict semantic reliability probability
$p(E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k) \le \delta)$ under measure $\mu$. -/
noncomputable def semanticReliabilityLe
    (μ : Measure Ω) (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) : ℝ :=
  μ.real {ω | semanticStateDistortion (Z ω) (ZHatHat ω) ≤ delta}

theorem semanticReliabilityLe_def
    (μ : Measure Ω) (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) :
    semanticReliabilityLe μ Z ZHatHat delta =
      μ.real {ω | semanticStateDistortion (Z ω) (ZHatHat ω) ≤ delta} := by
  rfl

/-- The strict semantic reliability probability
$p(E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k) < \delta)$ under measure $\mu$. -/
noncomputable def semanticReliabilityLt
    (μ : Measure Ω) (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) : ℝ :=
  μ.real {ω | semanticStateDistortion (Z ω) (ZHatHat ω) < delta}

theorem semanticReliabilityLt_def
    (μ : Measure Ω) (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) :
    semanticReliabilityLt μ Z ZHatHat delta =
      μ.real {ω | semanticStateDistortion (Z ω) (ZHatHat ω) < delta} := by
  rfl

/-- Semantic reliability $p(E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k) \le \delta)$ is
nonnegative. -/
theorem semanticReliabilityLe_nonneg
    (μ : Measure Ω) (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) :
    0 ≤ semanticReliabilityLe μ Z ZHatHat delta :=
  measureReal_nonneg

/-- Strict semantic reliability $p(E(\boldsymbol{z}_k, \doublehat{\boldsymbol{z}}_k) < \delta)$ is
nonnegative. -/
theorem semanticReliabilityLt_nonneg
    (μ : Measure Ω) (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) :
    0 ≤ semanticReliabilityLt μ Z ZHatHat delta :=
  measureReal_nonneg

/-- On a finite measure space, non-strict semantic reliability is monotone in $\delta$. -/
theorem semanticReliabilityLe_mono (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z ZHatHat : Ω → d → ℝ) {delta₁ delta₂ : ℝ} (hdelta : delta₁ ≤ delta₂) :
    semanticReliabilityLe μ Z ZHatHat delta₁ ≤ semanticReliabilityLe μ Z ZHatHat delta₂ := by
  rw [semanticReliabilityLe_def, semanticReliabilityLe_def]
  exact measureReal_mono fun _ hω ↦ le_trans hω hdelta

/-- On a finite measure space, strict semantic reliability is monotone in $\delta$. -/
theorem semanticReliabilityLt_mono (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z ZHatHat : Ω → d → ℝ) {delta₁ delta₂ : ℝ} (hdelta : delta₁ ≤ delta₂) :
    semanticReliabilityLt μ Z ZHatHat delta₁ ≤ semanticReliabilityLt μ Z ZHatHat delta₂ := by
  rw [semanticReliabilityLt_def, semanticReliabilityLt_def]
  exact measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω hdelta

/-- On a finite measure space, strict semantic reliability is bounded above by non-strict semantic
reliability. -/
theorem semanticReliabilityLt_le_semanticReliabilityLe (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z ZHatHat : Ω → d → ℝ) (delta : ℝ) :
    semanticReliabilityLt μ Z ZHatHat delta ≤ semanticReliabilityLe μ Z ZHatHat delta := by
  rw [semanticReliabilityLt_def, semanticReliabilityLe_def]
  exact measureReal_mono fun _ (hω : semanticStateDistortion _ _ < delta) ↦ le_of_lt hω

/-- Under exact state reconstruction on a probability space, non-strict semantic reliability equals
$1$ for any $\delta \ge 0$. -/
theorem semanticReliabilityLe_exact_reconstruction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → d → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    semanticReliabilityLe μ Z Z delta = 1 := by
  have hUniv : {ω : Ω | semanticStateDistortion (Z ω) (Z ω) ≤ delta} = Set.univ := by
    ext ω; simp [hdelta]
  rw [semanticReliabilityLe_def, hUniv, probReal_univ]

/-- Under exact state reconstruction on a probability space, strict semantic reliability equals
$1$ for any $\delta > 0$. -/
theorem semanticReliabilityLt_exact_reconstruction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → d → ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    semanticReliabilityLt μ Z Z delta = 1 := by
  have hUniv : {ω : Ω | semanticStateDistortion (Z ω) (Z ω) < delta} = Set.univ := by
    ext ω; simp [hdelta]
  rw [semanticReliabilityLt_def, hUniv, probReal_univ]

variable {κ : Type*}

/-- The semantic reliability constraint: every user $k \in \mathcal{K}$ achieves semantic
reliability probability at least $1 - \epsilon$. -/
def IsP1Reliable (relProb : κ → ℝ) (eps : ℝ) : Prop :=
  ∀ k, 1 - eps ≤ relProb k

theorem isP1Reliable_def (relProb : κ → ℝ) (eps : ℝ) :
    IsP1Reliable relProb eps ↔ ∀ k, 1 - eps ≤ relProb k :=
  Iff.rfl

@[simp, grind =]
theorem isP1Reliable_iff (relProb : κ → ℝ) (eps : ℝ) :
    IsP1Reliable relProb eps ↔ ∀ k, 1 - eps ≤ relProb k :=
  Iff.rfl

/-- Relaxing the outage tolerance $\epsilon_1 \le \epsilon_2$ preserves feasibility of the
semantic reliability constraint. -/
theorem isP1Reliable_mono_eps {relProb : κ → ℝ} {eps₁ eps₂ : ℝ}
    (h : IsP1Reliable relProb eps₁) (heps : eps₁ ≤ eps₂) :
    IsP1Reliable relProb eps₂ := fun k ↦ by linarith [h k]

/-- The max-min fairness objective $\min_{k \in \mathcal{K}} \mathbb{E}_q[S_k(\boldsymbol{z}_k;
\boldsymbol{y}_k)]$, evaluating the minimum expected extracted semantic information across all
users $k \in \mathcal{K}$. -/
def minUserSemanticInfo [Fintype κ] [Nonempty κ] (expectedSemInfo : κ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty expectedSemInfo

theorem minUserSemanticInfo_def [Fintype κ] [Nonempty κ] (expectedSemInfo : κ → ℝ) :
    minUserSemanticInfo expectedSemInfo =
      Finset.univ.inf' Finset.univ_nonempty expectedSemInfo := by
  rfl

/-- Every user's expected semantic information is at least `minUserSemanticInfo`. -/
theorem minUserSemanticInfo_le [Fintype κ] [Nonempty κ] (expectedSemInfo : κ → ℝ) (k : κ) :
    minUserSemanticInfo expectedSemInfo ≤ expectedSemInfo k :=
  Finset.inf'_le expectedSemInfo (Finset.mem_univ k)

@[simp, grind =]
theorem le_minUserSemanticInfo_iff [Fintype κ] [Nonempty κ]
    {c : ℝ} {expectedSemInfo : κ → ℝ} :
    c ≤ minUserSemanticInfo expectedSemInfo ↔ ∀ k, c ≤ expectedSemInfo k := by
  rw [minUserSemanticInfo_def, Finset.le_inf'_iff]
  simp

@[simp]
theorem minUserSemanticInfo_const [Fintype κ] [Nonempty κ] (c : ℝ) :
    minUserSemanticInfo (fun _ : κ ↦ c) = c := by
  simp [minUserSemanticInfo_def]

end SemanticReliabilityAndP1

/-! ### Extracted semantic information measure and matrix Jensen upper bound -/

section ExtractedSemanticInformation

variable {zIdx zHatIdx : Type*} [Fintype zIdx] [Fintype zHatIdx]

/-- The receiver's expected extracted semantic information:
$$\sum_{\boldsymbol{z}_k} p(\boldsymbol{y}_k \mid \boldsymbol{z}_k) S_s(\boldsymbol{z}_k)
\left[\sum_{\doublehat{\boldsymbol{z}}_k}
p_{\mathrm{post}}(\doublehat{\boldsymbol{z}}_k)
\log \frac{p_{\mathrm{post}}(\doublehat{\boldsymbol{z}}_k)}{
p_{\mathrm{prior}}(\doublehat{\boldsymbol{z}}_k)}\, Z_{\doublehat{z}_k z_k}\right].$$ -/
noncomputable def extractedSemanticInfo
    (pYGivenZ Ss : zIdx → ℝ) (pPost pPrior : zHatIdx → ℝ)
    (Zsim : zHatIdx → zIdx → ℝ) : ℝ :=
  ∑ z : zIdx, pYGivenZ z * Ss z *
    ∑ zh : zHatIdx, pPost zh * Real.log (pPost zh / pPrior zh) * Zsim zh z

theorem extractedSemanticInfo_def
    (pYGivenZ Ss : zIdx → ℝ) (pPost pPrior : zHatIdx → ℝ)
    (Zsim : zHatIdx → zIdx → ℝ) :
    extractedSemanticInfo pYGivenZ Ss pPost pPrior Zsim =
      ∑ z : zIdx, pYGivenZ z * Ss z *
        ∑ zh : zHatIdx, pPost zh * Real.log (pPost zh / pPrior zh) * Zsim zh z := by
  rfl

/-- Expansion of `extractedSemanticInfo` in terms of the semantic weight
$w_{\widehat{z}_k} = p(\boldsymbol{y}_k \mid z_k)\, S_s(z_k)\, Z_{\doublehat{z}_k z_k}$. -/
theorem extractedSemanticInfo_eq_sum_semanticWeight
    (pYGivenZ Ss : zIdx → ℝ) (pPost pPrior : zHatIdx → ℝ)
    (Zsim : zHatIdx → zIdx → ℝ) :
    extractedSemanticInfo pYGivenZ Ss pPost pPrior Zsim =
      ∑ z : zIdx, ∑ zh : zHatIdx,
        semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z) *
          (pPost zh * Real.log (pPost zh / pPrior zh)) := by
  rw [extractedSemanticInfo_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun zh _ ↦ ?_
  rw [semanticWeight_def]
  ring

/-- When the copresheaf similarity $Z_{\doublehat{z}_k z_k}$ is identically $1$, the extracted
semantic information factorizes into the total weighted source semantic information times the
canonical discrete Kullback-Leibler divergence `InformationTheory.discreteKLDiv`. -/
theorem extractedSemanticInfo_of_similarity_one_eq_discreteKLDiv
    (pYGivenZ Ss : zIdx → ℝ) (pPost pPrior : zHatIdx → ℝ)
    {Zsim : zHatIdx → zIdx → ℝ} (hZ : ∀ zh z, Zsim zh z = 1) :
    extractedSemanticInfo pYGivenZ Ss pPost pPrior Zsim =
      (∑ z : zIdx, pYGivenZ z * Ss z) *
        InformationTheory.discreteKLDiv pPost pPrior := by
  rw [extractedSemanticInfo_def, InformationTheory.discreteKLDiv_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun zh _ ↦ ?_
  rw [hZ zh z, mul_one]

/-- Under unit similarity $Z_{\doublehat{z}_k z_k} = 1$, nonnegative source weights
$p(\boldsymbol{y}_k \mid \boldsymbol{z}_k) S_s(\boldsymbol{z}_k) \ge 0$, and probability mass
functions `pPost` and `pPrior` with `pPost` supported inside the support of `pPrior`, the
receiver's extracted semantic information is nonnegative via Gibbs' inequality
(`InformationTheory.discreteKLDiv_nonneg`). -/
theorem extractedSemanticInfo_nonneg_of_similarity_one
    {pYGivenZ Ss : zIdx → ℝ} {pPost pPrior : zHatIdx → ℝ} {Zsim : zHatIdx → zIdx → ℝ}
    (hZ : ∀ zh z, Zsim zh z = 1) (hw : ∀ z, 0 ≤ pYGivenZ z * Ss z)
    (hPost : ∀ zh, 0 ≤ pPost zh) (hPrior : ∀ zh, 0 ≤ pPrior zh)
    (hPostSum : ∑ zh : zHatIdx, pPost zh = 1) (hPriorSum : ∑ zh : zHatIdx, pPrior zh = 1)
    (hsupp : ∀ zh, pPrior zh = 0 → pPost zh = 0) :
    0 ≤ extractedSemanticInfo pYGivenZ Ss pPost pPrior Zsim := by
  rw [extractedSemanticInfo_of_similarity_one_eq_discreteKLDiv pYGivenZ Ss pPost pPrior hZ]
  exact mul_nonneg (Finset.sum_nonneg fun z _ ↦ hw z)
    (InformationTheory.discreteKLDiv_nonneg hPost hPrior hPostSum hPriorSum hsupp)

/-- The log-determinant upper bound expression for the extracted semantic information:
$$\sum_{\boldsymbol{z}_k} p(\boldsymbol{y}_k \mid \boldsymbol{z}_k) S_s(\boldsymbol{z}_k)
\left[\sum_{\doublehat{\boldsymbol{z}}_t} \log\det(\boldsymbol{R}_{\overline{k}}^{-1}
\boldsymbol{R}_k)\, Z_{\doublehat{z}_k z_k}\right].$$ -/
noncomputable def semanticInfoUpperBound
    (pYGivenZ Ss : zIdx → ℝ) (Zsim : zHatIdx → zIdx → ℝ) (logDetRatio : ℝ) : ℝ :=
  ∑ z : zIdx, pYGivenZ z * Ss z * ∑ zh : zHatIdx, logDetRatio * Zsim zh z

theorem semanticInfoUpperBound_def
    (pYGivenZ Ss : zIdx → ℝ) (Zsim : zHatIdx → zIdx → ℝ) (logDetRatio : ℝ) :
    semanticInfoUpperBound pYGivenZ Ss Zsim logDetRatio =
      ∑ z : zIdx, pYGivenZ z * Ss z * ∑ zh : zHatIdx, logDetRatio * Zsim zh z := by
  rfl

/-- Equivalence of `semanticInfoUpperBound` with the sum over $(z_k, \doublehat{z}_k)$ weighted by
$w_{\widehat{z}_k} = p(\boldsymbol{y}_k \mid z_k)\, S_s(z_k)\, Z_{\doublehat{z}_k z_k}$. -/
theorem semanticInfoUpperBound_eq_sum_semanticWeight
    (pYGivenZ Ss : zIdx → ℝ) (Zsim : zHatIdx → zIdx → ℝ) (logDetRatio : ℝ) :
    semanticInfoUpperBound pYGivenZ Ss Zsim logDetRatio =
      ∑ z : zIdx, ∑ zh : zHatIdx,
        semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z) * logDetRatio := by
  rw [semanticInfoUpperBound_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun zh _ ↦ ?_
  rw [semanticWeight_def]
  ring

/-- Pointwise upper bound for Equation (5): when semantic weights are nonnegative and each
extracted-state KL summand is bounded above by `logDetRatio`, the receiver's extracted semantic
information is bounded above by `semanticInfoUpperBound`. -/
theorem extractedSemanticInfo_le_semanticInfoUpperBound
    {pYGivenZ Ss : zIdx → ℝ} {pPost pPrior : zHatIdx → ℝ}
    {Zsim : zHatIdx → zIdx → ℝ} {logDetRatio : ℝ}
    (hw : ∀ z zh, 0 ≤ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z))
    (hbound : ∀ zh, pPost zh * Real.log (pPost zh / pPrior zh) ≤ logDetRatio) :
    extractedSemanticInfo pYGivenZ Ss pPost pPrior Zsim ≤
      semanticInfoUpperBound pYGivenZ Ss Zsim logDetRatio := by
  rw [extractedSemanticInfo_eq_sum_semanticWeight, semanticInfoUpperBound_eq_sum_semanticWeight]
  exact Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun zh _ ↦
    mul_le_mul_of_nonneg_left (hbound zh) (hw z zh)

/-- **Matrix Jensen upper bound for the semantic information objective**: for finite probability
weights `q` summing to `1`, a complex positive definite interference-plus-noise covariance
$\boldsymbol{R}_{\overline{k}}$, positive semidefinite random signal covariances
$\boldsymbol{S}(\omega)$, and nonnegative semantic weights
$w_{\widehat{z}_k} \ge 0$, taking $\mathbb{E}_q$ inside $\log\det(\boldsymbol{R}_{\overline{k}}^{-1}
(\boldsymbol{S} + \boldsymbol{R}_{\overline{k}}))$ yields a valid upper bound via complex Hermitian
matrix Jensen's inequality (`expected_log_re_det_inv_mul_le`). -/
theorem expected_semanticInfoUpperBound_le {Ω r : Type*} [Fintype Ω] [Fintype r] [DecidableEq r]
    {pYGivenZ Ss : zIdx → ℝ} {Zsim : zHatIdx → zIdx → ℝ}
    {R_kbar : Matrix r r ℂ} (hRbar : R_kbar.PosDef)
    {S : Ω → Matrix r r ℂ} (hS : ∀ ω, (S ω).PosSemidef)
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1)
    (hw : ∀ z zh, 0 ≤ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z)) :
    ∑ ω : Ω, q ω * semanticInfoUpperBound pYGivenZ Ss Zsim
        (Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re) ≤
      semanticInfoUpperBound pYGivenZ Ss Zsim
        (Real.log (R_kbar⁻¹ * ((∑ ω : Ω, (q ω : ℂ) • S ω) + R_kbar)).det.re) := by
  let W : ℝ := ∑ z : zIdx, ∑ zh : zHatIdx, semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z)
  have hW_nonneg : 0 ≤ W :=
    Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun zh _ ↦ hw z zh
  have hFactor : ∀ x : ℝ, semanticInfoUpperBound pYGivenZ Ss Zsim x = W * x := by
    intro x
    rw [semanticInfoUpperBound_eq_sum_semanticWeight]
    simp_rw [← Finset.sum_mul]
    rfl
  have hLHS :
      ∑ ω : Ω, q ω * semanticInfoUpperBound pYGivenZ Ss Zsim
          (Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re) =
        W * ∑ ω : Ω, q ω * Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re := by
    simp_rw [hFactor]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  rw [hLHS, hFactor]
  exact mul_le_mul_of_nonneg_left (expected_log_re_det_inv_mul_le hRbar hS hq hsum) hW_nonneg

/-- **Unified Equation (5) step `(a)` expectation upper bound**: combining the per-state capacity
bound $p_{\mathrm{post}}(\doublehat{\boldsymbol{z}}_k) \log\frac{p_{\mathrm{post}}(
\doublehat{\boldsymbol{z}}_k)}{p_{\mathrm{prior}}(\doublehat{\boldsymbol{z}}_k)} \le
\log\det(\boldsymbol{R}_{\overline{k}}^{-1}(\boldsymbol{S}(\omega) +
\boldsymbol{R}_{\overline{k}}))$
with nonnegative semantic weights $w_{\widehat{z}_k} \ge 0$ and the matrix Jensen inequality
`expected_semanticInfoUpperBound_le` bounds the expected extracted semantic information directly
by the log-determinant at the expected signal covariance $\sum_{\omega} q(\omega)
\boldsymbol{S}(\omega)$. -/
theorem expected_extractedSemanticInfo_le_upperBound {Ω r : Type*} [Fintype Ω] [Fintype r]
    [DecidableEq r] {pYGivenZ Ss : zIdx → ℝ} {pPost pPrior : Ω → zHatIdx → ℝ}
    {Zsim : zHatIdx → zIdx → ℝ}
    {R_kbar : Matrix r r ℂ} (hRbar : R_kbar.PosDef)
    {S : Ω → Matrix r r ℂ} (hS : ∀ ω, (S ω).PosSemidef)
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1)
    (hw : ∀ z zh, 0 ≤ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z))
    (hcap : ∀ ω zh,
      pPost ω zh * Real.log (pPost ω zh / pPrior ω zh) ≤
        Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re) :
    ∑ ω : Ω, q ω * extractedSemanticInfo pYGivenZ Ss (pPost ω) (pPrior ω) Zsim ≤
      semanticInfoUpperBound pYGivenZ Ss Zsim
        (Real.log (R_kbar⁻¹ * ((∑ ω : Ω, (q ω : ℂ) • S ω) + R_kbar)).det.re) := by
  have hPoint : ∀ ω : Ω,
      extractedSemanticInfo pYGivenZ Ss (pPost ω) (pPrior ω) Zsim ≤
        semanticInfoUpperBound pYGivenZ Ss Zsim
          (Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re) :=
    fun ω ↦ extractedSemanticInfo_le_semanticInfoUpperBound hw (hcap ω)
  calc
    ∑ ω : Ω, q ω * extractedSemanticInfo pYGivenZ Ss (pPost ω) (pPrior ω) Zsim
      ≤ ∑ ω : Ω, q ω * semanticInfoUpperBound pYGivenZ Ss Zsim
          (Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hPoint ω) (hq ω)
    _ ≤ semanticInfoUpperBound pYGivenZ Ss Zsim
          (Real.log (R_kbar⁻¹ * ((∑ ω : Ω, (q ω : ℂ) • S ω) + R_kbar)).det.re) :=
        expected_semanticInfoUpperBound_le hRbar hS hq hsum hw

/-- Concrete non-vacuity witness for `expected_extractedSemanticInfo_le_upperBound` on $2 \times 2$
complex matrices ($\Omega = \mathrm{Fin}\ 2$, $|\mathcal{Z}_k| = 1$, $|\widehat{\mathcal{Z}}_k| =
2$):
all matrix positivity, normalization, semantic-weight, and per-state capacity hypotheses hold
simultaneously, the upper bound holds, and the resulting upper bound is strictly positive. -/
theorem expected_extractedSemanticInfo_le_upperBound_witness :
    let R_kbar : Matrix (Fin 2) (Fin 2) ℂ := 1
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let pYGivenZ : Fin 1 → ℝ := fun _ ↦ 1
    let Ss : Fin 1 → ℝ := fun _ ↦ 1
    let Zsim : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let pPost : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let pPrior : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    R_kbar.PosDef ∧
      (∀ ω : Fin 2, (S ω).PosSemidef) ∧
      (∀ ω : Fin 2, 0 ≤ q ω) ∧
      (∑ ω : Fin 2, q ω = 1) ∧
      (∀ (z : Fin 1) (zh : Fin 2), 0 ≤ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z)) ∧
      (∀ (ω : Fin 2) (zh : Fin 2),
        pPost ω zh * Real.log (pPost ω zh / pPrior ω zh) ≤
          Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re) ∧
      (∑ ω : Fin 2, q ω * extractedSemanticInfo pYGivenZ Ss (pPost ω) (pPrior ω) Zsim ≤
        semanticInfoUpperBound pYGivenZ Ss Zsim
          (Real.log (R_kbar⁻¹ * ((∑ ω : Fin 2, (q ω : ℂ) • S ω) + R_kbar)).det.re)) ∧
      0 < semanticInfoUpperBound pYGivenZ Ss Zsim
        (Real.log (R_kbar⁻¹ * ((∑ ω : Fin 2, (q ω : ℂ) • S ω) + R_kbar)).det.re) := by
  intro R_kbar S q pYGivenZ Ss Zsim pPost pPrior
  have hRbar : R_kbar.PosDef := Matrix.PosDef.one
  have hS : ∀ ω : Fin 2, (S ω).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hq : ∀ ω : Fin 2, 0 ≤ q ω := fun _ ↦ by norm_num
  have hsum : ∑ ω : Fin 2, q ω = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [q]
  have hw : ∀ (z : Fin 1) (zh : Fin 2),
      0 ≤ semanticWeight (pYGivenZ z) (Ss z) (Zsim zh z) :=
    fun _ _ ↦ by simp [semanticWeight_def, pYGivenZ, Ss, Zsim]
  have hDet : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      A = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) → A.det.re = 4 := by
    intro A hA
    rw [hA, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  have hSingle : (R_kbar⁻¹ * (S 0 + R_kbar)).det.re = 4 := by
    apply hDet
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R_kbar, S] <;> norm_num
  have hcap : ∀ (ω : Fin 2) (zh : Fin 2),
      pPost ω zh * Real.log (pPost ω zh / pPrior ω zh) ≤
        Real.log (R_kbar⁻¹ * (S ω + R_kbar)).det.re := by
    intro ω zh
    have hω : R_kbar⁻¹ * (S ω + R_kbar) = R_kbar⁻¹ * (S 0 + R_kbar) := rfl
    rw [hω, hSingle]
    simp only [pPost, pPrior, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero]
    exact Real.log_nonneg (by norm_num)
  have hBound := expected_extractedSemanticInfo_le_upperBound hRbar hS hq hsum hw hcap
  have hSumS : ∑ ω : Fin 2, (q ω : ℂ) • S ω = 1 := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, S] <;> norm_num
  have hAvgDet : (R_kbar⁻¹ * ((∑ ω : Fin 2, (q ω : ℂ) • S ω) + R_kbar)).det.re = 4 := by
    rw [hSumS]
    exact hSingle
  have hPos : 0 < semanticInfoUpperBound pYGivenZ Ss Zsim
      (Real.log (R_kbar⁻¹ * ((∑ ω : Fin 2, (q ω : ℂ) • S ω) + R_kbar)).det.re) := by
    rw [hAvgDet, semanticInfoUpperBound_def]
    simp only [pYGivenZ, Ss, Zsim, mul_one, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, Nat.cast_ofNat]
    exact mul_pos zero_lt_two (Real.log_pos (by norm_num))
  exact ⟨hRbar, hS, hq, hsum, hw, hcap, hBound, hPos⟩

end ExtractedSemanticInformation

/-! ### Covariance matrices and expectation expansion -/

section CovarianceAndExpectationExpansion

variable {κ n m d : Type*}

/-- Single-user transmit covariance matrix
$\boldsymbol{V}_i \boldsymbol{z}_i \boldsymbol{z}_i^T \boldsymbol{V}_i^H \in
\mathbb{C}^{M \times M}$. -/
def userTransmitCov [Fintype d] (V_i : Matrix m d ℂ) (z_i : d → ℝ) : Matrix m m ℂ :=
  V_i * causalOuterMatrix z_i * V_iᴴ

theorem userTransmitCov_def [Fintype d] (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    userTransmitCov V_i z_i = V_i * causalOuterMatrix z_i * V_iᴴ := by
  rfl

@[simp, grind =]
theorem userTransmitCov_zero_left [Fintype d] (z_i : d → ℝ) :
    userTransmitCov (0 : Matrix m d ℂ) z_i = 0 := by
  simp [userTransmitCov_def]

@[simp, grind =]
theorem userTransmitCov_zero_right [Fintype d] (V_i : Matrix m d ℂ) :
    userTransmitCov V_i (0 : d → ℝ) = 0 := by
  simp [userTransmitCov_def]

/-- The single-user transmit covariance is the rank-1 outer product of the transmitted antenna
vector $\boldsymbol{V}_i \boldsymbol{z}_i$ with its conjugate transpose. -/
theorem userTransmitCov_eq_vecMulVec [Fintype d] (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    userTransmitCov V_i z_i =
      vecMulVec (V_i *ᵥ toComplexVec z_i) (star (V_i *ᵥ toComplexVec z_i)) := by
  ext a b
  rw [userTransmitCov_def, vecMulVec_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, causalOuterMatrix_apply, conjTranspose_apply, mulVec, dotProduct,
    toComplexVec_apply, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The single-user transmit covariance matrix is Hermitian. -/
theorem isHermitian_userTransmitCov [Fintype d] (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    (userTransmitCov V_i z_i).IsHermitian := by
  rw [IsHermitian, userTransmitCov_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_causalOuterMatrix, Matrix.mul_assoc]

/-- The single-user transmit covariance matrix is positive semidefinite. -/
theorem posSemidef_userTransmitCov [Fintype d] (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    (userTransmitCov V_i z_i).PosSemidef := by
  refine ⟨isHermitian_userTransmitCov V_i z_i, fun x ↦ ?_⟩
  let v : m → ℂ := V_i *ᵥ toComplexVec z_i
  have hQuad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * userTransmitCov V_i z_i i j * xj) =
        star (x.sum fun i xi ↦ star (v i) * xi) * (x.sum fun j xj ↦ star (v j) * xj) := by
    simp only [userTransmitCov_eq_vecMulVec, vecMulVec_apply, Finsupp.sum, star_sum, star_mul',
      star_star, Pi.star_apply, v]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hQuad]
  exact star_mul_self_nonneg _

/-- The Hermitian quadratic form $\boldsymbol{u}^H (\boldsymbol{V}_i \boldsymbol{z}_i
\boldsymbol{z}_i^T \boldsymbol{V}_i^H) \boldsymbol{u}$ has nonnegative real part. -/
theorem re_dotProduct_userTransmitCov_nonneg [Fintype m] [Fintype d]
    (V_i : Matrix m d ℂ) (z_i : d → ℝ) (u : m → ℂ) :
    0 ≤ (star u ⬝ᵥ (userTransmitCov V_i z_i *ᵥ u)).re :=
  (Complex.le_def.mp ((posSemidef_userTransmitCov V_i z_i).dotProduct_mulVec_nonneg u)).1

/-- Single-user combined receive covariance matrix
$\boldsymbol{W}_k^H \widehat{\boldsymbol{H}}_k \boldsymbol{V}_i \boldsymbol{z}_i
\boldsymbol{z}_i^T \boldsymbol{V}_i^H \widehat{\boldsymbol{H}}_k^H \boldsymbol{W}_k \in
\mathbb{C}^{D \times D}$. -/
def userReceivedCov [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    Matrix d d ℂ :=
  W_kᴴ * HHat_k * userTransmitCov V_i z_i * HHat_kᴴ * W_k

theorem userReceivedCov_def [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    userReceivedCov W_k HHat_k V_i z_i =
      W_kᴴ * HHat_k * userTransmitCov V_i z_i * HHat_kᴴ * W_k := by
  rfl

/-- The combined receive covariance equals `userTransmitCov` applied to the effective combined
matrix $\boldsymbol{W}_k^H \widehat{\boldsymbol{H}}_k \boldsymbol{V}_i$. -/
theorem userReceivedCov_eq_userTransmitCov [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    userReceivedCov W_k HHat_k V_i z_i =
      userTransmitCov (W_kᴴ * HHat_k * V_i) z_i := by
  rw [userReceivedCov_def, userTransmitCov_def, userTransmitCov_def, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Rank-1 outer product factorization of the combined receive covariance matrix. -/
theorem userReceivedCov_eq_vecMulVec [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    userReceivedCov W_k HHat_k V_i z_i =
      vecMulVec ((W_kᴴ * HHat_k * V_i) *ᵥ toComplexVec z_i)
        (star ((W_kᴴ * HHat_k * V_i) *ᵥ toComplexVec z_i)) := by
  rw [userReceivedCov_eq_userTransmitCov, userTransmitCov_eq_vecMulVec]

/-- The single-user combined receive covariance matrix is Hermitian. -/
theorem isHermitian_userReceivedCov [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    (userReceivedCov W_k HHat_k V_i z_i).IsHermitian := by
  rw [userReceivedCov_eq_userTransmitCov]
  exact isHermitian_userTransmitCov _ _

/-- The single-user combined receive covariance matrix is positive semidefinite. -/
theorem posSemidef_userReceivedCov [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ) :
    (userReceivedCov W_k HHat_k V_i z_i).PosSemidef := by
  rw [userReceivedCov_eq_userTransmitCov]
  exact posSemidef_userTransmitCov _ _

/-- The Hermitian quadratic form of `userReceivedCov` has nonnegative real part. -/
theorem re_dotProduct_userReceivedCov_nonneg [Fintype n] [Fintype m] [Fintype d]
    (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ) (V_i : Matrix m d ℂ) (z_i : d → ℝ)
    (u : d → ℂ) :
    0 ≤ (star u ⬝ᵥ (userReceivedCov W_k HHat_k V_i z_i *ᵥ u)).re := by
  rw [userReceivedCov_eq_userTransmitCov]
  exact re_dotProduct_userTransmitCov_nonneg _ _ u

/-- Interference-plus-noise covariance matrix
$\boldsymbol{R}_{\overline{k}} = \sum_{i \neq k} \boldsymbol{C}_i + \sigma^2 \boldsymbol{I}$. -/
def interferenceNoiseCov [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) (expectedCov : κ → Matrix d d ℂ) (sigma : ℝ) : Matrix d d ℂ :=
  (∑ i ∈ Finset.univ.erase k, expectedCov i) + ((sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)

theorem interferenceNoiseCov_def [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) (expectedCov : κ → Matrix d d ℂ) (sigma : ℝ) :
    interferenceNoiseCov k expectedCov sigma =
      (∑ i ∈ Finset.univ.erase k, expectedCov i) + ((sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  rfl

/-- Signal-plus-interference-plus-noise covariance matrix
$\boldsymbol{R}_k = \boldsymbol{C}_k + \boldsymbol{R}_{\overline{k}}$. -/
def signalInterferenceNoiseCov [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) (expectedCov : κ → Matrix d d ℂ) (sigma : ℝ) : Matrix d d ℂ :=
  expectedCov k + interferenceNoiseCov k expectedCov sigma

theorem signalInterferenceNoiseCov_def [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) (expectedCov : κ → Matrix d d ℂ) (sigma : ℝ) :
    signalInterferenceNoiseCov k expectedCov sigma =
      expectedCov k + interferenceNoiseCov k expectedCov sigma := by
  rfl

@[simp, grind =]
theorem signalInterferenceNoiseCov_sub_interferenceNoiseCov
    [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) (expectedCov : κ → Matrix d d ℂ) (sigma : ℝ) :
    signalInterferenceNoiseCov k expectedCov sigma -
      interferenceNoiseCov k expectedCov sigma = expectedCov k :=
  add_sub_cancel_right (expectedCov k) (interferenceNoiseCov k expectedCov sigma)

/-- The signal-plus-interference-plus-noise covariance matrix $\boldsymbol{R}_k$ equals the sum of
all users' expected receive covariance matrices plus $\sigma^2 \boldsymbol{I}$. -/
theorem signalInterferenceNoiseCov_eq_sum_all_add_noise
    [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) (expectedCov : κ → Matrix d d ℂ) (sigma : ℝ) :
    signalInterferenceNoiseCov k expectedCov sigma =
      (∑ i : κ, expectedCov i) + ((sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  rw [signalInterferenceNoiseCov_def, interferenceNoiseCov_def, ← add_assoc,
    Finset.add_sum_erase Finset.univ expectedCov (Finset.mem_univ k)]

/-- When each interfering user's expected receive covariance matrix is Hermitian,
$\boldsymbol{R}_{\overline{k}}$ is Hermitian. -/
theorem isHermitian_interferenceNoiseCov [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) {expectedCov : κ → Matrix d d ℂ}
    (hHerm : ∀ i ≠ k, (expectedCov i).IsHermitian) (sigma : ℝ) :
    (interferenceNoiseCov k expectedCov sigma).IsHermitian := by
  rw [IsHermitian, interferenceNoiseCov_def, conjTranspose_add, conjTranspose_sum,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_one]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ hHerm i (Finset.ne_of_mem_erase hi)

/-- When all users' expected receive covariance matrices are Hermitian, $\boldsymbol{R}_k$ is
Hermitian. -/
theorem isHermitian_signalInterferenceNoiseCov [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) {expectedCov : κ → Matrix d d ℂ}
    (hHerm : ∀ i, (expectedCov i).IsHermitian) (sigma : ℝ) :
    (signalInterferenceNoiseCov k expectedCov sigma).IsHermitian :=
  (hHerm k).add (isHermitian_interferenceNoiseCov k (fun i _ ↦ hHerm i) sigma)

/-- When each interfering user's expected receive covariance matrix is positive semidefinite and
$\sigma \neq 0$, the interference-plus-noise covariance matrix $\boldsymbol{R}_{\overline{k}}$ is
positive definite. -/
theorem posDef_interferenceNoiseCov [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) {expectedCov : κ → Matrix d d ℂ}
    (hPSD : ∀ i ≠ k, (expectedCov i).PosSemidef) {sigma : ℝ} (hsigma : sigma ≠ 0) :
    (interferenceNoiseCov k expectedCov sigma).PosDef := by
  have hSum : (∑ i ∈ Finset.univ.erase k, expectedCov i).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix d d ℂ ↦ M.PosSemidef)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero ?_
    intro i hi
    exact hPSD i (Finset.ne_of_mem_erase hi)
  have hNoise : (((sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)).PosDef := by
    have hsmul : ((sigma ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) = (sigma ^ 2) • (1 : Matrix d d ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (Matrix.PosDef.one (n := d) (R := ℂ)).smul (sq_pos_of_ne_zero hsigma)
  rw [interferenceNoiseCov_def, add_comm]
  exact hNoise.add_posSemidef hSum

/-- When all users' expected receive covariance matrices are positive semidefinite and
$\sigma \neq 0$, the signal-plus-interference-plus-noise covariance matrix $\boldsymbol{R}_k$ is
positive definite. -/
theorem posDef_signalInterferenceNoiseCov [Fintype κ] [DecidableEq κ] [DecidableEq d]
    (k : κ) {expectedCov : κ → Matrix d d ℂ}
    (hPSD : ∀ i, (expectedCov i).PosSemidef) {sigma : ℝ} (hsigma : sigma ≠ 0) :
    (signalInterferenceNoiseCov k expectedCov sigma).PosDef := by
  rw [signalInterferenceNoiseCov_def, add_comm]
  exact (posDef_interferenceNoiseCov k (fun i _ ↦ hPSD i) hsigma).add_posSemidef (hPSD k)

/-- Quadratic expansion of the single-user transmit covariance under the two-component beamforming
decomposition $\boldsymbol{V}_i = \lambda \widehat{\boldsymbol{V}}_i +
(1 - \lambda)\widetilde{\boldsymbol{V}}_i$. -/
theorem userTransmitCov_beamformingMatrix [Fintype d]
    (lam : ℝ) (VHat VTwiddle : Matrix m d ℂ) (z : d → ℝ) :
    userTransmitCov (beamformingMatrix lam VHat VTwiddle) z =
      ((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat z +
        ((lam * (1 - lam) : ℝ) : ℂ) • (VHat * causalOuterMatrix z * VTwiddleᴴ) +
        (((1 - lam) * lam : ℝ) : ℂ) • (VTwiddle * causalOuterMatrix z * VHatᴴ) +
        (((1 - lam) ^ 2 : ℝ) : ℂ) • userTransmitCov VTwiddle z := by
  rw [userTransmitCov_def, userTransmitCov_def, userTransmitCov_def,
    conjTranspose_beamformingMatrix, beamformingMatrix_def]
  ext a b
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

variable {Ω : Type*} [Fintype Ω]

/-- **Repaired transmit covariance expectation expansion**: under $\sum_\omega q(\omega) = 1$ and
zero-mean fluctuation $\sum_\omega q(\omega) \widetilde{\boldsymbol{V}}_i(\omega) = 0$, the cross
terms vanish and
$\mathbb{E}_q[\boldsymbol{V}_i \boldsymbol{z}_i \boldsymbol{z}_i^T \boldsymbol{V}_i^H] =
\lambda^2 \widehat{\boldsymbol{V}}_i \boldsymbol{z}_i \boldsymbol{z}_i^T
\widehat{\boldsymbol{V}}_i^H
+ (1 - \lambda)^2 \mathbb{E}_q[\widetilde{\boldsymbol{V}}_i \boldsymbol{z}_i \boldsymbol{z}_i^T
\widetilde{\boldsymbol{V}}_i^H]$. -/
theorem expected_userTransmitCov_of_zero_mean [Fintype d]
    {q : Ω → ℝ} (hq_sum : ∑ ω : Ω, q ω = 1)
    (lam : ℝ) (VHat_i : Matrix m d ℂ) (VTwiddle_i : Ω → Matrix m d ℂ) (z_i : d → ℝ)
    (hzero : ∑ ω : Ω, (q ω : ℂ) • VTwiddle_i ω = 0) :
    ∑ ω : Ω, (q ω : ℂ) • userTransmitCov (beamformingMatrix lam VHat_i (VTwiddle_i ω)) z_i =
      ((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i +
        (((1 - lam) ^ 2 : ℝ) : ℂ) •
          ∑ ω : Ω, (q ω : ℂ) • userTransmitCov (VTwiddle_i ω) z_i := by
  have hq_complex : ∑ ω : Ω, (q ω : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
  have hzero_adj : ∑ ω : Ω, (q ω : ℂ) • (VTwiddle_i ω)ᴴ = 0 := by
    have h1 := congr_arg conjTranspose hzero
    rw [conjTranspose_sum, conjTranspose_zero] at h1
    simpa [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] using h1
  have hCross1 :
      ∑ ω : Ω, (q ω : ℂ) •
        (((lam * (1 - lam) : ℝ) : ℂ) • (VHat_i * causalOuterMatrix z_i * (VTwiddle_i ω)ᴴ)) = 0 := by
    have hpull :
        ∑ ω : Ω, (q ω : ℂ) •
          (((lam * (1 - lam) : ℝ) : ℂ) • (VHat_i * causalOuterMatrix z_i * (VTwiddle_i ω)ᴴ)) =
          ((lam * (1 - lam) : ℝ) : ℂ) •
            ((VHat_i * causalOuterMatrix z_i) * ∑ ω : Ω, (q ω : ℂ) • (VTwiddle_i ω)ᴴ) := by
      rw [Matrix.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [Matrix.mul_smul, smul_comm]
    rw [hpull, hzero_adj, Matrix.mul_zero, smul_zero]
  have hCross2 :
      ∑ ω : Ω, (q ω : ℂ) •
        ((((1 - lam) * lam : ℝ) : ℂ) • (VTwiddle_i ω * causalOuterMatrix z_i * VHat_iᴴ)) = 0 := by
    have hpull :
        ∑ ω : Ω, (q ω : ℂ) •
          ((((1 - lam) * lam : ℝ) : ℂ) • (VTwiddle_i ω * causalOuterMatrix z_i * VHat_iᴴ)) =
          (((1 - lam) * lam : ℝ) : ℂ) •
            ((∑ ω : Ω, (q ω : ℂ) • VTwiddle_i ω) * causalOuterMatrix z_i * VHat_iᴴ) := by
      rw [Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [Matrix.smul_mul, Matrix.smul_mul, smul_comm]
    rw [hpull, hzero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  have hTerm1 :
      ∑ ω : Ω, (q ω : ℂ) • (((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i) =
        ((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i := by
    rw [← Finset.sum_smul, hq_complex, one_smul]
  have hTerm4 :
      ∑ ω : Ω, (q ω : ℂ) • ((((1 - lam) ^ 2 : ℝ) : ℂ) • userTransmitCov (VTwiddle_i ω) z_i) =
        (((1 - lam) ^ 2 : ℝ) : ℂ) •
          ∑ ω : Ω, (q ω : ℂ) • userTransmitCov (VTwiddle_i ω) z_i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ smul_comm _ _ _
  simp_rw [userTransmitCov_beamformingMatrix, smul_add, Finset.sum_add_distrib]
  rw [hTerm1, hCross1, hCross2, hTerm4, add_zero, add_zero]

/-- **Repaired combined receive covariance expectation expansion**: under $\sum_\omega q(\omega)
= 1$ and $\mathbb{E}_q[\widetilde{\boldsymbol{V}}_i] = 0$, the expected combined receive covariance
at user $k$ from user $i$ expands with weights $\lambda^2$ on $\widehat{\boldsymbol{V}}_i$ and
$(1 - \lambda)^2$ on $\widetilde{\boldsymbol{V}}_i$. -/
theorem expected_userReceivedCov_of_zero_mean [Fintype n] [Fintype m] [Fintype d]
    {q : Ω → ℝ} (hq_sum : ∑ ω : Ω, q ω = 1)
    (lam : ℝ) (W_k : Matrix n d ℂ) (HHat_k : Matrix n m ℂ)
    (VHat_i : Matrix m d ℂ) (VTwiddle_i : Ω → Matrix m d ℂ) (z_i : d → ℝ)
    (hzero : ∑ ω : Ω, (q ω : ℂ) • VTwiddle_i ω = 0) :
    ∑ ω : Ω, (q ω : ℂ) •
        userReceivedCov W_k HHat_k (beamformingMatrix lam VHat_i (VTwiddle_i ω)) z_i =
      W_kᴴ * HHat_k *
        (((lam ^ 2 : ℝ) : ℂ) • userTransmitCov VHat_i z_i +
          (((1 - lam) ^ 2 : ℝ) : ℂ) •
            ∑ ω : Ω, (q ω : ℂ) • userTransmitCov (VTwiddle_i ω) z_i) *
        HHat_kᴴ * W_k := by
  have hFactor :
      ∑ ω : Ω, (q ω : ℂ) •
          userReceivedCov W_k HHat_k (beamformingMatrix lam VHat_i (VTwiddle_i ω)) z_i =
        W_kᴴ * HHat_k *
          (∑ ω : Ω, (q ω : ℂ) •
            userTransmitCov (beamformingMatrix lam VHat_i (VTwiddle_i ω)) z_i) *
          HHat_kᴴ * W_k := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [userReceivedCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hFactor, expected_userTransmitCov_of_zero_mean hq_sum lam VHat_i VTwiddle_i z_i hzero]

/-- The literal printed right-hand side of the covariance expectation expansion over a finite
posterior distribution $q$ on $\Omega$, evaluated in the square dimension regime $N = M = D$ where
all matrix products in the printed expression are conformable. -/
def printedEqExpRHS [Fintype d]
    (q : Ω → ℝ) (lam : ℝ) (W_k HHat_k VHat_i : Matrix d d ℂ)
    (VTwiddle_i : Ω → Matrix d d ℂ) (z_i : d → ℝ) (fVHat : Matrix d d ℂ) : Matrix d d ℂ :=
  W_kᴴ * HHat_k *
    (((lam ^ 2 : ℝ) : ℂ) • (∑ ω : Ω, (q ω : ℂ) • userTransmitCov (VTwiddle_i ω) z_i) +
      ((lam ^ 2 : ℝ) : ℂ) • (causalOuterMatrix z_i).trace •
        (∑ ω : Ω, (q ω : ℂ) • (VTwiddle_i ω * (VTwiddle_i ω)ᴴ)) +
      (((1 - lam) ^ 2 : ℝ) : ℂ) • (VHat_iᴴ * causalOuterMatrix z_i * VHat_i)) *
    HHat_kᴴ * W_k + fVHat

theorem printedEqExpRHS_def [Fintype d]
    (q : Ω → ℝ) (lam : ℝ) (W_k HHat_k VHat_i : Matrix d d ℂ)
    (VTwiddle_i : Ω → Matrix d d ℂ) (z_i : d → ℝ) (fVHat : Matrix d d ℂ) :
    printedEqExpRHS q lam W_k HHat_k VHat_i VTwiddle_i z_i fVHat =
      W_kᴴ * HHat_k *
        (((lam ^ 2 : ℝ) : ℂ) • (∑ ω : Ω, (q ω : ℂ) • userTransmitCov (VTwiddle_i ω) z_i) +
          ((lam ^ 2 : ℝ) : ℂ) • (causalOuterMatrix z_i).trace •
            (∑ ω : Ω, (q ω : ℂ) • (VTwiddle_i ω * (VTwiddle_i ω)ᴴ)) +
          (((1 - lam) ^ 2 : ℝ) : ℂ) • (VHat_iᴴ * causalOuterMatrix z_i * VHat_i)) *
        HHat_kᴴ * W_k + fVHat := by
  rfl

/-- **Concrete counterexample to the swapped coefficients in the printed covariance expectation
formula**: on $1 \times 1$ carriers $M = N = D = 1$ (satisfying `ValidSubspaceDim 1 1 1`), for
$\lambda = 1$, $\widetilde{\boldsymbol{V}}_i = 0$ under a unit point-mass posterior $q$, and unit
$\boldsymbol{W}_k = \widehat{\boldsymbol{H}}_k = \widehat{\boldsymbol{V}}_i = 1$,
$\boldsymbol{z}_i = 1$, $f(\widehat{\boldsymbol{V}}_i) = 0$, the printed formula evaluates to $0$
whereas the true expected receive covariance evaluates to $1 \neq 0$. -/
theorem printedEqExp_ne_expected_userReceivedCov :
    ValidSubspaceDim 1 1 1 ∧
      (∑ _ : Fin 1, (1 : ℝ)) = 1 ∧
      (∑ _ : Fin 1, ((1 : ℝ) : ℂ) • (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 ∧
      printedEqExpRHS (Ω := Fin 1) (d := Fin 1)
        (fun _ ↦ 1) 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) 0 = 0 ∧
      (∑ _ : Fin 1, ((1 : ℝ) : ℂ) •
        userReceivedCov (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
          (beamformingMatrix 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ : Fin 1 ↦ 1)) = 1 ∧
      printedEqExpRHS (Ω := Fin 1) (d := Fin 1)
        (fun _ ↦ 1) 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) 0 ≠
      (∑ _ : Fin 1, ((1 : ℝ) : ℂ) •
        userReceivedCov (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
          (beamformingMatrix 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ : Fin 1 ↦ 1)) := by
  have hPrinted :
      printedEqExpRHS (Ω := Fin 1) (d := Fin 1)
        (fun _ ↦ 1) 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) 0 = 0 := by
    simp [printedEqExpRHS_def]
  have hTrue :
      (∑ _ : Fin 1, ((1 : ℝ) : ℂ) •
        userReceivedCov (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
          (beamformingMatrix 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ : Fin 1 ↦ 1)) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [userReceivedCov_def, userTransmitCov_def]
  refine ⟨validSubspaceDim_self 1, by simp, by simp, hPrinted, hTrue, ?_⟩
  rw [hPrinted, hTrue]
  intro h
  have h01 := congr_fun (congr_fun h 0) 0
  norm_num at h01

/-- **Impossibility of a universal remainder term $f(\widehat{\boldsymbol{V}}_i)$ for printed
Equation (6)**: on $1 \times 1$ carriers $M = N = D = 1$ (`ValidSubspaceDim 1 1 1`) with
$\lambda = 1$, $\boldsymbol{W}_k = \widehat{\boldsymbol{H}}_k = \widehat{\boldsymbol{V}}_i = 1$,
and $\boldsymbol{z}_i = 1$, both the point-mass fluctuation $\widetilde{\boldsymbol{V}}_i = 0$
under $q_1(0) = 1$ and the antithetic fluctuation $\widetilde{\boldsymbol{V}}_i(0) = 1$,
$\widetilde{\boldsymbol{V}}_i(1) = -1$ under $q_2(0) = q_2(1) = \frac{1}{2}$ are normalized and
zero-mean, yet no remainder matrix $f(\widehat{\boldsymbol{V}}_i)$ makes `printedEqExpRHS`
match the true expected receive covariance for both zero-mean posteriors simultaneously ($q_1$
forces $f(\widehat{\boldsymbol{V}}_i) = 1$, whereas $q_2$ gives $2 +
f(\widehat{\boldsymbol{V}}_i) = 1$, i.e., $f(\widehat{\boldsymbol{V}}_i) = -1$). -/
theorem printedEqExp_no_remainder_exists :
    let q₁ : Fin 1 → ℝ := fun _ ↦ 1
    let VTwiddle₁ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let q₂ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let VTwiddle₂ : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun ω ↦ if ω = 0 then 1 else -1
    let W_k : Matrix (Fin 1) (Fin 1) ℂ := 1
    let HHat_k : Matrix (Fin 1) (Fin 1) ℂ := 1
    let VHat_i : Matrix (Fin 1) (Fin 1) ℂ := 1
    let z_i : Fin 1 → ℝ := fun _ ↦ 1
    ValidSubspaceDim 1 1 1 ∧
      (∑ ω : Fin 1, q₁ ω) = 1 ∧
      (∑ ω : Fin 1, (q₁ ω : ℂ) • VTwiddle₁ ω) = 0 ∧
      (∑ ω : Fin 2, q₂ ω) = 1 ∧
      (∑ ω : Fin 2, (q₂ ω : ℂ) • VTwiddle₂ ω) = 0 ∧
      ¬ ∃ fVHat : Matrix (Fin 1) (Fin 1) ℂ,
        printedEqExpRHS q₁ 1 W_k HHat_k VHat_i VTwiddle₁ z_i fVHat =
          (∑ ω : Fin 1, (q₁ ω : ℂ) •
            userReceivedCov W_k HHat_k (beamformingMatrix 1 VHat_i (VTwiddle₁ ω)) z_i) ∧
        printedEqExpRHS q₂ 1 W_k HHat_k VHat_i VTwiddle₂ z_i fVHat =
          (∑ ω : Fin 2, (q₂ ω : ℂ) •
            userReceivedCov W_k HHat_k (beamformingMatrix 1 VHat_i (VTwiddle₂ ω)) z_i) := by
  intro q₁ VTwiddle₁ q₂ VTwiddle₂ W_k HHat_k VHat_i z_i
  have hNorm₁ : (∑ ω : Fin 1, q₁ ω) = 1 := by simp [q₁]
  have hZero₁ : (∑ ω : Fin 1, (q₁ ω : ℂ) • VTwiddle₁ ω) = 0 := by simp [q₁, VTwiddle₁]
  have hNorm₂ : (∑ ω : Fin 2, q₂ ω) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [q₂]
  have hZero₂ : (∑ ω : Fin 2, (q₂ ω : ℂ) • VTwiddle₂ ω) = 0 := by
    rw [Fin.sum_univ_two]
    simp [q₂, VTwiddle₂]
  have hTrue₁ :
      (∑ ω : Fin 1, (q₁ ω : ℂ) •
        userReceivedCov W_k HHat_k (beamformingMatrix 1 VHat_i (VTwiddle₁ ω)) z_i) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [q₁, W_k, HHat_k, VHat_i, VTwiddle₁, z_i, userReceivedCov_def, userTransmitCov_def]
  have hTrue₂ :
      (∑ ω : Fin 2, (q₂ ω : ℂ) •
        userReceivedCov W_k HHat_k (beamformingMatrix 1 VHat_i (VTwiddle₂ ω)) z_i) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Fin.sum_univ_two]
    simp [q₂, W_k, HHat_k, VHat_i, VTwiddle₂, z_i, userReceivedCov_def, userTransmitCov_def]
    norm_num
  have hRHS₁ : ∀ fVHat : Matrix (Fin 1) (Fin 1) ℂ,
      printedEqExpRHS q₁ 1 W_k HHat_k VHat_i VTwiddle₁ z_i fVHat = fVHat := by
    intro fVHat
    simp [printedEqExpRHS_def, q₁, W_k, HHat_k, VHat_i, VTwiddle₁, z_i]
  have hRHS₂ : ∀ fVHat : Matrix (Fin 1) (Fin 1) ℂ,
      printedEqExpRHS q₂ 1 W_k HHat_k VHat_i VTwiddle₂ z_i fVHat = (2 : ℂ) • 1 + fVHat := by
    intro fVHat
    ext i j
    fin_cases i
    fin_cases j
    simp only [printedEqExpRHS_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    simp [q₂, W_k, HHat_k, VHat_i, VTwiddle₂, z_i, userTransmitCov_def, trace_causalOuterMatrix]
    norm_num
  refine ⟨validSubspaceDim_self 1, hNorm₁, hZero₁, hNorm₂, hZero₂, ?_⟩
  rintro ⟨fVHat, hEq₁, hEq₂⟩
  rw [hRHS₁ fVHat, hTrue₁] at hEq₁
  rw [hRHS₂ fVHat, hTrue₂, hEq₁] at hEq₂
  have h00 := congr_fun (congr_fun hEq₂ 0) 0
  simp at h00

end CovarianceAndExpectationExpansion

end Papers.arxiv_2303_08017
