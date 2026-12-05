module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinglun Li, Li Shen, Guanghao Li, Quanjun
   Yin, Dacheng Tao, "DFedADMM: Dual Constraints Controlled Model Inconsistency for
   Decentralized Federated Learning", arXiv:2308.08290 (v1), https://arxiv.org/abs/2308.08290.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-!
# Problem Setup and DFedADMM / DFedADMM-SAM Algorithmic Dynamics

This module formalizes the decentralized federated learning problem setup, the centralized FedPD
augmented Lagrangian preliminary, the geometric decay weights $\gamma_k$ and $\gamma$, the
decentralized DFedADMM and DFedADMM-SAM algorithmic dynamics (both for general stochastic gradient
sequences and driven constructively by minibatch stochastic gradient oracles), and the structural
primal, dual, and auxiliary-sequence recursion identities of *DFedADMM: Dual Constraints Controlled
Model Inconsistency for Decentralized Federated Learning* (`arXiv:2308.08290v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2308_08290.globalObj`, `Papers.arxiv_2308_08290.localExpectedObj`,
  `Papers.arxiv_2308_08290.globalGrad`, `Papers.arxiv_2308_08290.IsGlobalLowerBound`:
  decentralized finite-sum stochastic optimization objective and global lower bound.
- `Papers.arxiv_2308_08290.IsConsensusConfig`, `Papers.arxiv_2308_08290.localAugLagrangian`,
  `Papers.arxiv_2308_08290.globalAugLagrangian`, `Papers.arxiv_2308_08290.IsFedPDPrimalUpdate`,
  `Papers.arxiv_2308_08290.fedPDDualUpdate`, `Papers.arxiv_2308_08290.fedPDServerUpdate`:
  global consensus constraint, augmented Lagrangian, and centralized FedPD updates.
- `Papers.arxiv_2308_08290.localWeight`, `Papers.arxiv_2308_08290.totalWeight`,
  `Papers.arxiv_2308_08290.sum_localWeight`,
  `Papers.arxiv_2308_08290.totalWeight_decay_factor_le_half`:
  local geometric decay weights $\gamma_k = (\eta_l / \lambda)(1 - \eta_l / \lambda)^{K-1-k}$,
  total weight $\gamma = 1 - (1 - \eta_l / \lambda)^K$, and exponential decay bounds.
- `Papers.arxiv_2308_08290.samPerturb`, `Papers.arxiv_2308_08290.samPerturbUnnorm`,
  `Papers.arxiv_2308_08290.localPrimalStep`, `Papers.arxiv_2308_08290.localPrimalIter`,
  `Papers.arxiv_2308_08290.localPrimalIter_sub_init_eq`,
  `Papers.arxiv_2308_08290.dualUpdate_localPrimalIter_eq`:
  normalized and unnormalized SAM perturbations, $K$-step local primal trajectory, and closed-form
  primal/dual updates.
- `Papers.arxiv_2308_08290.dfedAdmmPair`, `Papers.arxiv_2308_08290.clientModel`,
  `Papers.arxiv_2308_08290.dualVar`, `Papers.arxiv_2308_08290.avgModel`,
  `Papers.arxiv_2308_08290.auxSeqW`, `Papers.arxiv_2308_08290.auxSeqW_succ_eq`,
  `Papers.arxiv_2308_08290.dfedAdmmOraclePair`:
  multi-round DFedADMM / DFedADMM-SAM execution, minibatch-oracle realization, and SGD-type
  recursion for the auxiliary sequence $\mathbf{w}^t$.

## Source correspondence

- Section 3.1, `\label{finite_sum}` (Eq. 1): `globalObj`, `localExpectedObj`, `IsGlobalLowerBound`
- Section 3.2.1, `\label{finite_sum_conv}` (Eq. 2), `\label{x_update}` (Eq. 3),
  `\label{g_update}` (Eq. 4), `\label{average}` (Eq. 5): `IsConsensusConfig`,
  `localAugLagrangian`, `globalAugLagrangian`, `IsFedPDPrimalUpdate`, `fedPDDualUpdate`,
  `fedPDServerUpdate`
- Section 3.2.2–3.3, `\label{x_update_d}` (Eq. 6), `\label{local_update}` (Eq. 7),
  `\label{comm_update}` (Eq. 8), Algorithm `\label{Combined-DFedADMM}`: `samPerturb`,
  `samPerturbUnnorm`, `localPrimalStep`, `localPrimalIter`, `dualUpdate`, `preCommModel`,
  `gossipUpdate`, `dfedAdmmPair`, `samEvalModel`, `dfedAdmmOraclePair`
- Appendix, Lemma `\label{Delta}` (Lemma 2): `localPrimalIter_sub_init_eq`,
  `localPrimalIter_sub_init_eq_normalized`
- Appendix, Lemma `\label{update_g_hat}` (Lemma 3): `dualUpdate_localPrimalIter_eq`,
  `dualUpdate_localPrimalIter_eq_normalized`
- Appendix, Lemma 9 (`\label{w^t}`, Eq. 20): `auxSeqW_succ_eq_add_sub`, `auxSeqW_succ_eq`

## Formalization Notes

- Positivity and convexity properties of $\gamma_k$ and $\gamma = 1 - (1 - \eta_l / \lambda)^K$
  (`localWeight_nonneg`, `totalWeight_pos`, `totalWeight_le_one`,
  `one_sub_totalWeight_le_exp_neg_one`, `totalWeight_decay_factor_le_half`) require
  $\eta_l \le \lambda$ rather than $\eta_l \le 2\lambda$ (`tex/7-proof.tex:421`); see
  `README.md#formalization-notes`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

/-! ### Section 3.1 & 3.2.1: Problem Setup and FedPD Augmented Lagrangian -/

/-- Global finite-sum objective $f(x) = \frac{1}{m} \sum_{i=1}^m f_i(x)$ over $m$ clients. -/
noncomputable def globalObj {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (x : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f i x
theorem globalObj_def {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (x : E) :
    globalObj f x = (m : ℝ)⁻¹ * ∑ i : Fin m, f i x := by rfl
@[simp, grind =] theorem globalObj_apply {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (x : E) :
    globalObj f x = (m : ℝ)⁻¹ * ∑ i : Fin m, f i x := by rfl

/-- Local expected objective $f_i(x) = \mathbb{E}_{\xi \sim \mathcal{D}_i}[F_i(x; \xi)]$. -/
noncomputable def localExpectedObj {Ξ E : Type*} [MeasurableSpace Ξ]
    (μ_i : MeasureTheory.Measure Ξ) (F_i : E → Ξ → ℝ) (x : E) : ℝ := ∫ ξ, F_i x ξ ∂μ_i
theorem localExpectedObj_def {Ξ E : Type*} [MeasurableSpace Ξ]
    (μ_i : MeasureTheory.Measure Ξ) (F_i : E → Ξ → ℝ) (x : E) :
    localExpectedObj μ_i F_i x = ∫ ξ, F_i x ξ ∂μ_i := by rfl
@[simp, grind =] theorem localExpectedObj_apply {Ξ E : Type*} [MeasurableSpace Ξ]
    (μ_i : MeasureTheory.Measure Ξ) (F_i : E → Ξ → ℝ) (x : E) :
    localExpectedObj μ_i F_i x = ∫ ξ, F_i x ξ ∂μ_i := by rfl

/-- Global gradient $\nabla f(x) = \frac{1}{m} \sum_{i=1}^m \nabla f_i(x)$. -/
noncomputable def globalGrad {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin m → E → E) (x : E) : E := (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i x
theorem globalGrad_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin m → E → E) (x : E) :
    globalGrad gradF x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i x := by rfl
@[simp, grind =] theorem globalGrad_apply {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin m → E → E) (x : E) :
    globalGrad gradF x = (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i x := by rfl

/-- Predicate stating that $f^*$ is a uniform lower bound of the global objective $f$. -/
def IsGlobalLowerBound {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (fStar : ℝ) : Prop :=
  ∀ x : E, fStar ≤ globalObj f x
theorem isGlobalLowerBound_def {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (fStar : ℝ) :
    IsGlobalLowerBound f fStar = (∀ x : E, fStar ≤ globalObj f x) := by rfl
@[simp, grind =] theorem isGlobalLowerBound_iff {m : ℕ} {E : Type*}
    (f : Fin m → E → ℝ) (fStar : ℝ) :
    IsGlobalLowerBound f fStar ↔ ∀ x : E, fStar ≤ globalObj f x := by rfl
theorem IsGlobalLowerBound.le_globalObj {m : ℕ} {E : Type*} {f : Fin m → E → ℝ} {fStar : ℝ}
    (h : IsGlobalLowerBound f fStar) (x : E) : fStar ≤ globalObj f x := by exact h x

/-- Global consensus constraint $x_i = x_0$ for all clients $i \in [m]$. -/
def IsConsensusConfig {m : ℕ} {E : Type*} (x₀ : E) (x : Fin m → E) : Prop := ∀ i : Fin m, x i = x₀
theorem isConsensusConfig_def {m : ℕ} {E : Type*} (x₀ : E) (x : Fin m → E) :
    IsConsensusConfig x₀ x = (∀ i : Fin m, x i = x₀) := by rfl
@[simp, grind =] theorem isConsensusConfig_iff {m : ℕ} {E : Type*} (x₀ : E) (x : Fin m → E) :
    IsConsensusConfig x₀ x ↔ ∀ i : Fin m, x i = x₀ := by rfl

/-- Under consensus $x_i = x_0$, the average of local objectives coincides with $f(x_0)$. -/
theorem globalObj_eq_of_isConsensusConfig {m : ℕ} {E : Type*}
    (f : Fin m → E → ℝ) (x₀ : E) (x : Fin m → E) (hc : IsConsensusConfig x₀ x) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, f i (x i) = globalObj f x₀ := by simp [hc _]

/-- Local augmented Lagrangian $\mathcal{L}_i(x_i, x_0, \hat{g}_i)$. -/
noncomputable def localAugLagrangian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f_i : E → ℝ) (x_i x₀ gHat_i : E) : ℝ :=
  f_i x_i - ⟪gHat_i, x_i - x₀⟫_ℝ + (2 * lam)⁻¹ * ‖x_i - x₀‖ ^ 2
theorem localAugLagrangian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f_i : E → ℝ) (x_i x₀ gHat_i : E) :
    localAugLagrangian lam f_i x_i x₀ gHat_i =
      f_i x_i - ⟪gHat_i, x_i - x₀⟫_ℝ + (2 * lam)⁻¹ * ‖x_i - x₀‖ ^ 2 := by rfl
@[simp] theorem localAugLagrangian_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f_i : E → ℝ) (x₀ gHat_i : E) :
    localAugLagrangian lam f_i x₀ x₀ gHat_i = f_i x₀ := by simp [localAugLagrangian]

/-- Global augmented Lagrangian $\mathcal{L}(x_{0:m}, \hat{g})$. -/
noncomputable def globalAugLagrangian {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f : Fin m → E → ℝ) (x₀ : E) (x gHat : Fin m → E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, localAugLagrangian lam (f i) (x i) x₀ (gHat i)
theorem globalAugLagrangian_def {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f : Fin m → E → ℝ) (x₀ : E) (x gHat : Fin m → E) :
    globalAugLagrangian lam f x₀ x gHat =
      (m : ℝ)⁻¹ * ∑ i : Fin m, localAugLagrangian lam (f i) (x i) x₀ (gHat i) := by rfl

/-- At a consensus configuration $x_i = x_0$, the global augmented Lagrangian equals $f(x_0)$. -/
theorem globalAugLagrangian_of_isConsensusConfig {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f : Fin m → E → ℝ) (x₀ : E) (x gHat : Fin m → E) (hc : IsConsensusConfig x₀ x) :
    globalAugLagrangian lam f x₀ x gHat = globalObj f x₀ := by
  simp [globalAugLagrangian, hc _]

/-- Centralized FedPD primal update minimizing $\mathcal{L}_i(\cdot, x_0^t, \hat{g}_i^t)$. -/
def IsFedPDPrimalUpdate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f_i : E → ℝ) (x₀ gHat_i xNext_i : E) : Prop :=
  ∀ x : E, localAugLagrangian lam f_i xNext_i x₀ gHat_i ≤ localAugLagrangian lam f_i x x₀ gHat_i
theorem isFedPDPrimalUpdate_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f_i : E → ℝ) (x₀ gHat_i xNext_i : E) :
    IsFedPDPrimalUpdate lam f_i x₀ gHat_i xNext_i =
      (∀ x : E,
        localAugLagrangian lam f_i xNext_i x₀ gHat_i ≤ localAugLagrangian lam f_i x x₀ gHat_i) := by
  rfl
@[simp, grind =] theorem isFedPDPrimalUpdate_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (f_i : E → ℝ) (x₀ gHat_i xNext_i : E) :
    IsFedPDPrimalUpdate lam f_i x₀ gHat_i xNext_i ↔
      ∀ x : E,
        localAugLagrangian lam f_i xNext_i x₀ gHat_i ≤ localAugLagrangian lam f_i x x₀ gHat_i := by
  rfl

/-- Centralized FedPD dual update $\hat{g}_i^{t+1}$. -/
noncomputable def fedPDDualUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (x₀ gHat_i xNext_i : E) : E := gHat_i - lam⁻¹ • (xNext_i - x₀)
theorem fedPDDualUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (x₀ gHat_i xNext_i : E) :
    fedPDDualUpdate lam x₀ gHat_i xNext_i = gHat_i - lam⁻¹ • (xNext_i - x₀) := by rfl

/-- Centralized FedPD server aggregation update. -/
noncomputable def fedPDServerUpdate {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (xNext gHatNext : Fin m → E) : E :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, (xNext i - lam • gHatNext i)
theorem fedPDServerUpdate_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (xNext gHatNext : Fin m → E) :
    fedPDServerUpdate lam xNext gHatNext =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (xNext i - lam • gHatNext i) := by rfl

/-- Server update summand identity after substituting the dual update. -/
theorem fedPDServerUpdate_term_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (x₀ gHat_i xNext_i : E) :
    xNext_i - lam • fedPDDualUpdate lam x₀ gHat_i xNext_i =
      (2 : ℝ) • xNext_i - x₀ - lam • gHat_i := by
  rw [fedPDDualUpdate, smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]; module

/-- Server aggregation formula after substituting the dual update. -/
theorem fedPDServerUpdate_eq_of_fedPDDualUpdate {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {lam : ℝ} (hlam : lam ≠ 0) (x₀ : E) (gHat xNext : Fin m → E) :
    fedPDServerUpdate lam xNext (fun i ↦ fedPDDualUpdate lam x₀ (gHat i) (xNext i)) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, ((2 : ℝ) • xNext i - x₀ - lam • gHat i) := by
  simp [fedPDServerUpdate, fedPDServerUpdate_term_eq hlam]

/-! ### Section 3.2.2 & Appendix: Local Decay Weights $\gamma_k$ and $\gamma$ -/

/-- Local iteration decay weight $\gamma_k = (\eta_l / \lambda)(1 - \eta_l / \lambda)^{K-1-k}$. -/
noncomputable def localWeight (η_l lam : ℝ) (K k : ℕ) : ℝ :=
  (η_l / lam) * (1 - η_l / lam) ^ (K - 1 - k)
theorem localWeight_def (η_l lam : ℝ) (K k : ℕ) :
    localWeight η_l lam K k = (η_l / lam) * (1 - η_l / lam) ^ (K - 1 - k) := by rfl

/-- Total local weight $\gamma = 1 - (1 - \eta_l / \lambda)^K$. -/
noncomputable def totalWeight (η_l lam : ℝ) (K : ℕ) : ℝ := 1 - (1 - η_l / lam) ^ K
theorem totalWeight_def (η_l lam : ℝ) (K : ℕ) :
    totalWeight η_l lam K = 1 - (1 - η_l / lam) ^ K := by rfl
@[simp] theorem totalWeight_zero (η_l lam : ℝ) : totalWeight η_l lam 0 = 0 := by simp [totalWeight]
@[simp] theorem one_sub_totalWeight (η_l lam : ℝ) (K : ℕ) :
    1 - totalWeight η_l lam K = (1 - η_l / lam) ^ K := by simp [totalWeight]

/-- Unconditional recurrence for `localWeight` when incrementing $K \mapsto K + 1$. -/
theorem localWeight_succ_of_lt (η_l lam : ℝ) {K k : ℕ} (hk : k < K) :
    localWeight η_l lam (K + 1) k = (1 - η_l / lam) * localWeight η_l lam K k := by
  have hexp : K - k = (K - 1 - k) + 1 := by omega
  simp only [localWeight, Nat.add_sub_cancel, hexp, pow_succ]; ring

@[simp] theorem localWeight_succ_self (η_l lam : ℝ) (K : ℕ) :
    localWeight η_l lam (K + 1) K = η_l / lam := by simp [localWeight]

/-- The sum of the local weights over $k \in \{0, \dots, K-1\}$ equals $\gamma$. -/
theorem sum_localWeight (η_l lam : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, localWeight η_l lam K k = totalWeight η_l lam K := by
  induction K with
  | zero => simp [totalWeight]
  | succ K ih =>
    rw [Finset.sum_range_succ, localWeight_succ_self]
    have hsum : ∑ k ∈ Finset.range K, localWeight η_l lam (K + 1) k =
        (1 - η_l / lam) * ∑ k ∈ Finset.range K, localWeight η_l lam K k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ localWeight_succ_of_lt η_l lam (Finset.mem_range.mp hk)
    rw [hsum, ih]; simp only [totalWeight, pow_succ]; ring

/-- Nonnegativity of $\gamma_k$ when $0 \le \eta_l \le \lambda$ and $\lambda > 0$. -/
theorem localWeight_nonneg {η_l lam : ℝ} (hη : 0 ≤ η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (K k : ℕ) : 0 ≤ localWeight η_l lam K k :=
  mul_nonneg (div_nonneg hη hlam.le)
    (pow_nonneg (sub_nonneg.mpr ((div_le_one hlam).mpr hle)) _)

/-- Strict positivity of $\gamma$ when $0 < \eta_l \le \lambda$ and $K \ge 1$. -/
theorem totalWeight_pos {η_l lam : ℝ} {K : ℕ} (hη : 0 < η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (hK : 1 ≤ K) : 0 < totalWeight η_l lam K := by
  unfold totalWeight
  have hdiv_pos : 0 < η_l / lam := div_pos hη hlam
  have hdiv_le_one : η_l / lam ≤ 1 := (div_le_one hlam).mpr hle
  have hpow_lt : (1 - η_l / lam) ^ K < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hdiv_le_one) (by linarith) (by omega)
  linarith

/-- Upper bound $\gamma \le 1$ when $\eta_l \le \lambda$ and $\lambda > 0$. -/
theorem totalWeight_le_one {η_l lam : ℝ} (hlam : 0 < lam)
    (hle : η_l ≤ lam) (K : ℕ) : totalWeight η_l lam K ≤ 1 := by
  unfold totalWeight
  have hpow : 0 ≤ (1 - η_l / lam) ^ K :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one hlam).mpr hle)) K
  linarith

/-- Nonnegativity $0 \le 1 - \gamma$ when $\eta_l \le \lambda$ and $\lambda > 0$. -/
theorem one_sub_totalWeight_nonneg {η_l lam : ℝ} (hlam : 0 < lam)
    (hle : η_l ≤ lam) (K : ℕ) : 0 ≤ 1 - totalWeight η_l lam K := by
  linarith [totalWeight_le_one hlam hle K]

/-- The normalized weights $\gamma_k / \gamma$ sum to $1$ whenever $\gamma \ne 0$. -/
theorem sum_localWeight_div_totalWeight {η_l lam : ℝ} {K : ℕ}
    (hγ : totalWeight η_l lam K ≠ 0) :
    ∑ k ∈ Finset.range K, localWeight η_l lam K k / totalWeight η_l lam K = 1 := by
  rw [← Finset.sum_div, sum_localWeight, div_self hγ]

/-- Exponential bound $1 - \gamma \le e^{-1}$ when $K \ge \lambda / \eta_l$. -/
theorem one_sub_totalWeight_le_exp_neg_one {η_l lam : ℝ} {K : ℕ}
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) :
    1 - totalWeight η_l lam K ≤ Real.exp (-1) := by
  rw [one_sub_totalWeight]
  have hbase_nonneg : 0 ≤ 1 - η_l / lam := sub_nonneg.mpr ((div_le_one hlam).mpr hle)
  have hbase_le : 1 - η_l / lam ≤ Real.exp (-(η_l / lam)) := by
    linarith [Real.add_one_le_exp (-(η_l / lam))]
  have hpow : (1 - η_l / lam) ^ K ≤ (Real.exp (-(η_l / lam))) ^ K :=
    pow_le_pow_left₀ hbase_nonneg hbase_le K
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (K : ℝ) * -(η_l / lam) ≤ -1 := by
    have hpos : 0 < η_l / lam := div_pos hη hlam
    have hmul1 : (lam / η_l) * (η_l / lam) ≤ (K : ℝ) * (η_l / lam) :=
      mul_le_mul_of_nonneg_right hK hpos.le
    have hcancel : (lam / η_l) * (η_l / lam) = 1 := by field_simp [hη.ne', hlam.ne']
    linarith
  exact hpow.trans (Real.exp_le_exp.mpr hmul)

/-- Lower bound $\gamma \ge 1 - e^{-1}$ when $K \ge \lambda / \eta_l$. -/
theorem one_sub_exp_neg_one_le_totalWeight {η_l lam : ℝ} {K : ℕ}
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) :
    1 - Real.exp (-1) ≤ totalWeight η_l lam K := by
  linarith [one_sub_totalWeight_le_exp_neg_one hη hlam hle hK]

private theorem exp_neg_one_lt_two_fifths : Real.exp (-1) < 2 / 5 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]

/-- Upper bound $1 / \gamma < 2$ when $0 < \eta_l \le \lambda$ and $K \ge \lambda / \eta_l$. -/
theorem inv_totalWeight_lt_two {η_l lam : ℝ} {K : ℕ}
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) :
    (totalWeight η_l lam K)⁻¹ < 2 := by
  have h1 := one_sub_exp_neg_one_le_totalWeight hη hlam hle hK
  have hexp := exp_neg_one_lt_two_fifths
  rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith

/-- Key decay-factor bound $(\gamma - 1)^2 (1 + ((\gamma - 1) / \gamma)^2) \le 1 / 2$. -/
theorem totalWeight_decay_factor_le_half {η_l lam : ℝ} {K : ℕ}
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) :
    (totalWeight η_l lam K - 1) ^ 2 *
      (1 + ((totalWeight η_l lam K - 1) / totalWeight η_l lam K) ^ 2) ≤ 1 / 2 := by
  set γ := totalWeight η_l lam K
  have h1 : 1 - γ ≤ 2 / 5 :=
    (one_sub_totalWeight_le_exp_neg_one hη hlam hle hK).trans exp_neg_one_lt_two_fifths.le
  have h0 : 0 ≤ 1 - γ := one_sub_totalWeight_nonneg hlam hle K
  have hγ_pos : 0 < γ := by linarith
  have hsq1 : (γ - 1) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
    rw [show (γ - 1) ^ 2 = (1 - γ) ^ 2 by ring]; exact pow_le_pow_left₀ h0 h1 2
  have hdiv : (1 - γ) / γ ≤ 2 / 3 := by rw [div_le_iff₀ hγ_pos]; linarith
  have hsq2 : ((γ - 1) / γ) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
    rw [show ((γ - 1) / γ) ^ 2 = ((1 - γ) / γ) ^ 2 by ring]
    exact pow_le_pow_left₀ (div_nonneg h0 hγ_pos.le) hdiv 2
  have hprod : (γ - 1) ^ 2 * (1 + ((γ - 1) / γ) ^ 2) ≤
      (2 / 5 : ℝ) ^ 2 * (1 + (2 / 3 : ℝ) ^ 2) :=
    mul_le_mul hsq1 (by linarith) (by positivity) (by norm_num)
  exact hprod.trans (by norm_num)

/-- Squared-norm Jensen inequality for convex combinations weighted by $\gamma_k / \gamma$. -/
theorem norm_sum_localWeight_div_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {η_l lam : ℝ} {K : ℕ} (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (v : ℕ → E) :
    ‖∑ k ∈ Finset.range K, (localWeight η_l lam K k / totalWeight η_l lam K) • v k‖ ^ 2 ≤
      ∑ k ∈ Finset.range K, (localWeight η_l lam K k / totalWeight η_l lam K) * ‖v k‖ ^ 2 := by
  set w : ℕ → ℝ := fun k ↦ localWeight η_l lam K k / totalWeight η_l lam K
  have hγ_pos : 0 < totalWeight η_l lam K := totalWeight_pos hη hlam hle hK
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦
    div_nonneg (localWeight_nonneg hη.le hlam hle K k) hγ_pos.le
  have hw_sum : ∑ k ∈ Finset.range K, w k = 1 := sum_localWeight_div_totalWeight hγ_pos.ne'
  have htri : ‖∑ k ∈ Finset.range K, w k • v k‖ ≤ ∑ k ∈ Finset.range K, w k * ‖v k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [norm_smul, Real.norm_of_nonneg (hw_nonneg k)]
  have hsq_le : ‖∑ k ∈ Finset.range K, w k • v k‖ ^ 2 ≤ (∑ k ∈ Finset.range K, w k * ‖v k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ k ∈ Finset.range K, w k * ‖v k‖) ^ 2 ≤
      (∑ k ∈ Finset.range K, w k) * (∑ k ∈ Finset.range K, w k * ‖v k‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k) * ‖v k‖)
    have hL : ∑ k ∈ Finset.range K, Real.sqrt (w k) * (Real.sqrt (w k) * ‖v k‖) =
        ∑ k ∈ Finset.range K, w k * ‖v k‖ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg k)]
    have hR1 : ∑ k ∈ Finset.range K, Real.sqrt (w k) ^ 2 = ∑ k ∈ Finset.range K, w k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hw_nonneg k)
    have hR2 : ∑ k ∈ Finset.range K, (Real.sqrt (w k) * ‖v k‖) ^ 2 =
        ∑ k ∈ Finset.range K, w k * ‖v k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nonneg k)]
    rwa [hL, hR1, hR2] at h1
  rw [hw_sum, one_mul] at hcs
  exact hsq_le.trans hcs

/-- Squared-norm convexity for a two-point convex combination in a real inner product space. -/
theorem norm_convex_comb_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (u v : E) :
    ‖(1 - γ) • u + γ • v‖ ^ 2 ≤ (1 - γ) * ‖u‖ ^ 2 + γ * ‖v‖ ^ 2 := by
  have hdiff : (1 - γ) * ‖u‖ ^ 2 + γ * ‖v‖ ^ 2 - ‖(1 - γ) • u + γ • v‖ ^ 2 =
      γ * (1 - γ) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg h0,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hnonneg : 0 ≤ γ * (1 - γ) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _)
  linarith

/-! ### Section 3.2.2–3.3 & Appendix: DFedADMM / DFedADMM-SAM Dynamics and Lemmas 2, 3, 9 -/

/-- Normalized SAM perturbation step $\breve{x} = x + \rho \frac{g_1}{\|g_1\|}$. -/
noncomputable def samPerturb {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (ρ : ℝ) (x g₁ : E) : E := x + (ρ / ‖g₁‖) • g₁
theorem samPerturb_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (ρ : ℝ) (x g₁ : E) : samPerturb ρ x g₁ = x + (ρ / ‖g₁‖) • g₁ := by rfl
@[simp] theorem samPerturb_zero_left {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (x g₁ : E) : samPerturb 0 x g₁ = x := by simp [samPerturb]
@[simp] theorem samPerturb_zero_right {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (ρ : ℝ) (x : E) : samPerturb ρ x 0 = x := by simp [samPerturb]

/-- The normalized SAM perturbation satisfies $\|\breve{x} - x\| \le |\rho|$. -/
theorem norm_samPerturb_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (x g₁ : E) : ‖samPerturb ρ x g₁ - x‖ ≤ |ρ| := by
  simp only [samPerturb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
  by_cases h : ‖g₁‖ = 0 <;> simp [h]

/-- Squared-norm upper bound $\|\breve{x} - x\|^2 \le \rho^2$ for normalized SAM perturbation. -/
theorem norm_samPerturb_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (x g₁ : E) : ‖samPerturb ρ x g₁ - x‖ ^ 2 ≤ ρ ^ 2 := by
  rw [← sq_abs ρ]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_samPerturb_sub_le ρ x g₁) 2

/-- Unnormalized SAM perturbation step $\breve{x} = x + \rho g_1$. -/
def samPerturbUnnorm {E : Type*} [AddCommGroup E] [Module ℝ E] (ρ : ℝ) (x g₁ : E) : E :=
  x + ρ • g₁
theorem samPerturbUnnorm_def {E : Type*} [AddCommGroup E] [Module ℝ E] (ρ : ℝ) (x g₁ : E) :
    samPerturbUnnorm ρ x g₁ = x + ρ • g₁ := by rfl
@[simp] theorem samPerturbUnnorm_zero_left {E : Type*} [AddCommGroup E] [Module ℝ E] (x g₁ : E) :
    samPerturbUnnorm 0 x g₁ = x := by simp [samPerturbUnnorm]
theorem norm_samPerturbUnnorm_sub_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (x g₁ : E) : ‖samPerturbUnnorm ρ x g₁ - x‖ ^ 2 = ρ ^ 2 * ‖g₁‖ ^ 2 := by
  simp [samPerturbUnnorm, norm_smul, mul_pow]

/-- Single local primal gradient step. -/
noncomputable def localPrimalStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat x g : E) : E :=
  x - η_l • (g - gHat + lam⁻¹ • (x - xInit))
theorem localPrimalStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat x g : E) :
    localPrimalStep η_l lam xInit gHat x g = x - η_l • (g - gHat + lam⁻¹ • (x - xInit)) := by rfl

/-- Offset recurrence for a single local primal step. -/
theorem localPrimalStep_sub_init {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat x g : E) :
    localPrimalStep η_l lam xInit gHat x g - xInit =
      (1 - η_l / lam) • (x - xInit) - η_l • (g - gHat) := by
  rw [localPrimalStep, div_eq_mul_inv, sub_smul, one_smul, mul_smul]; module

/-- $K$-step local primal trajectory $k \mapsto x_{i,k}^t$ from $x_{\mathrm{init}}$. -/
noncomputable def localPrimalIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat : E) (g : ℕ → E) : ℕ → E
  | 0 => xInit
  | k + 1 => localPrimalStep η_l lam xInit gHat (localPrimalIter η_l lam xInit gHat g k) (g k)
@[simp] theorem localPrimalIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat : E) (g : ℕ → E) :
    localPrimalIter η_l lam xInit gHat g 0 = xInit := by rfl
@[simp] theorem localPrimalIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat : E) (g : ℕ → E) (k : ℕ) :
    localPrimalIter η_l lam xInit gHat g (k + 1) =
      localPrimalStep η_l lam xInit gHat (localPrimalIter η_l lam xInit gHat g k) (g k) := by rfl

/-- One-step offset recurrence for `localPrimalIter`. -/
theorem localPrimalIter_succ_sub_init {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat : E) (g : ℕ → E) (k : ℕ) :
    localPrimalIter η_l lam xInit gHat g (k + 1) - xInit =
      (1 - η_l / lam) • (localPrimalIter η_l lam xInit gHat g k - xInit) -
        η_l • (g k - gHat) := by
  rw [localPrimalIter_succ, localPrimalStep_sub_init]

/-- Closed-form expression for the $K$-step local primal displacement $\Delta_{i,K}^t$. -/
theorem localPrimalIter_sub_init_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (hlam : lam ≠ 0) (xInit gHat : E) (g : ℕ → E) (K : ℕ) :
    localPrimalIter η_l lam xInit gHat g K - xInit =
      -(lam • ∑ k ∈ Finset.range K, localWeight η_l lam K k • g k) +
        (totalWeight η_l lam K * lam) • gHat := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [localPrimalIter_succ_sub_init, ih, Finset.sum_range_succ, localWeight_succ_self]
    have hsum : ∑ k ∈ Finset.range K, localWeight η_l lam (K + 1) k • g k =
        (1 - η_l / lam) • ∑ k ∈ Finset.range K, localWeight η_l lam K k • g k := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [localWeight_succ_of_lt η_l lam (Finset.mem_range.mp hk), mul_smul]
    rw [hsum]
    have hη_eq : lam * (η_l / lam) = η_l := mul_div_cancel₀ η_l hlam
    have hγ_step : (1 - η_l / lam) * (totalWeight η_l lam K * lam) + η_l =
        totalWeight η_l lam (K + 1) * lam := by
      simp only [totalWeight, pow_succ]
      calc
        (1 - η_l / lam) * ((1 - (1 - η_l / lam) ^ K) * lam) + η_l
          = (1 - (1 - η_l / lam) ^ K * (1 - η_l / lam)) * lam -
              (lam * (η_l / lam) - η_l) := by ring
        _ = (1 - (1 - η_l / lam) ^ K * (1 - η_l / lam)) * lam := by
          rw [hη_eq, sub_self, sub_zero]
    rw [smul_add, smul_neg, ← smul_comm lam (1 - η_l / lam), smul_add,
      ← mul_smul lam (η_l / lam) (g K), hη_eq, mul_smul, ← hγ_step]; module

/-- Normalized closed-form expression for the $K$-step local primal displacement. -/
theorem localPrimalIter_sub_init_eq_normalized {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (hlam : lam ≠ 0) {K : ℕ} (hγ : totalWeight η_l lam K ≠ 0)
    (xInit gHat : E) (g : ℕ → E) :
    localPrimalIter η_l lam xInit gHat g K - xInit =
      -((lam * totalWeight η_l lam K) •
          ∑ k ∈ Finset.range K, (localWeight η_l lam K k / totalWeight η_l lam K) • g k) +
        (totalWeight η_l lam K * lam) • gHat := by
  rw [localPrimalIter_sub_init_eq η_l lam hlam]
  have hsum : ∑ k ∈ Finset.range K, localWeight η_l lam K k • g k =
      totalWeight η_l lam K •
        ∑ k ∈ Finset.range K, (localWeight η_l lam K k / totalWeight η_l lam K) • g k := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ hγ]
  rw [hsum, smul_smul]

/-- Local dual variable update $\hat{g}_i^t = \hat{g}_i^{t-1} - \lambda^{-1}(x_{i,K}^t - x_i^t)$. -/
noncomputable def dualUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (xInit xK gHat : E) : E := gHat - lam⁻¹ • (xK - xInit)
theorem dualUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (xInit xK gHat : E) :
    dualUpdate lam xInit xK gHat = gHat - lam⁻¹ • (xK - xInit) := by rfl

/-- Closed-form dual update after $K$ local primal iterations. -/
theorem dualUpdate_localPrimalIter_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (hlam : lam ≠ 0) (xInit gHat : E) (g : ℕ → E) (K : ℕ) :
    dualUpdate lam xInit (localPrimalIter η_l lam xInit gHat g K) gHat =
      (1 - totalWeight η_l lam K) • gHat +
        ∑ k ∈ Finset.range K, localWeight η_l lam K k • g k := by
  have hcancel : lam⁻¹ * (totalWeight η_l lam K * lam) = totalWeight η_l lam K := by
    rw [mul_comm (totalWeight η_l lam K) lam, inv_mul_cancel_left₀ hlam]
  rw [dualUpdate, localPrimalIter_sub_init_eq η_l lam hlam, smul_add, smul_neg,
    smul_smul, smul_smul, inv_mul_cancel₀ hlam, hcancel, one_smul]; module

/-- Normalized closed-form dual update after $K$ local primal iterations. -/
theorem dualUpdate_localPrimalIter_eq_normalized {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (hlam : lam ≠ 0) {K : ℕ} (hγ : totalWeight η_l lam K ≠ 0)
    (xInit gHat : E) (g : ℕ → E) :
    dualUpdate lam xInit (localPrimalIter η_l lam xInit gHat g K) gHat =
      (1 - totalWeight η_l lam K) • gHat +
        totalWeight η_l lam K •
          ∑ k ∈ Finset.range K, (localWeight η_l lam K k / totalWeight η_l lam K) • g k := by
  rw [dualUpdate_localPrimalIter_eq η_l lam hlam, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_smul, mul_div_cancel₀ _ hγ]

/-- Pre-communication client model $z_i^t = x_{i,K}^t - \lambda \hat{g}_i^{t-1}$. -/
noncomputable def preCommModel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (xK gHat : E) : E := xK - lam • gHat
theorem preCommModel_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (xK gHat : E) : preCommModel lam xK gHat = xK - lam • gHat := by rfl

/-- Exact relation $z_i^t - x_i^t = -\lambda \hat{g}_i^t$. -/
theorem preCommModel_sub_init_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (hlam : lam ≠ 0) (xInit xK gHat : E) :
    preCommModel lam xK gHat - xInit = -(lam • dualUpdate lam xInit xK gHat) := by
  rw [preCommModel, dualUpdate, smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]; module

/-- Peer-to-peer gossip aggregation $x_i^{t+1} = \sum_{l=1}^m W_{i,l} z_l^t$. -/
noncomputable def gossipUpdate {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → E) (i : Fin m) : E := ∑ l : Fin m, W i l • z l
theorem gossipUpdate_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → E) (i : Fin m) :
    gossipUpdate W z i = ∑ l : Fin m, W i l • z l := by rfl
@[simp] theorem gossipUpdate_zero {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) : gossipUpdate W (0 : Fin m → E) = 0 := by
  ext i; simp [gossipUpdate]
theorem gossipUpdate_add {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → E) :
    gossipUpdate W (x + y) = gossipUpdate W x + gossipUpdate W y := by
  ext i; simp [gossipUpdate, smul_add, Finset.sum_add_distrib]
theorem gossipUpdate_sub {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → E) :
    gossipUpdate W (x - y) = gossipUpdate W x - gossipUpdate W y := by
  ext i; simp [gossipUpdate, smul_sub, Finset.sum_sub_distrib]
theorem gossipUpdate_sub_left {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W₁ W₂ : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → E) :
    gossipUpdate (W₁ - W₂) z = gossipUpdate W₁ z - gossipUpdate W₂ z := by
  ext i; simp [gossipUpdate, sub_smul, Finset.sum_sub_distrib]
theorem gossipUpdate_smul {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (x : Fin m → E) :
    gossipUpdate W (c • x) = c • gossipUpdate W x := by
  ext i; rw [gossipUpdate, Pi.smul_apply, gossipUpdate, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Pi.smul_apply, smul_comm]
@[simp] theorem gossipUpdate_one {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin m → E) : gossipUpdate (1 : Matrix (Fin m) (Fin m) ℝ) x = x := by
  ext i; simp [gossipUpdate, Matrix.one_apply]
theorem gossipUpdate_comp {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W₁ W₂ : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → E) :
    gossipUpdate W₁ (gossipUpdate W₂ z) = gossipUpdate (W₁ * W₂) z := by
  ext i
  simp only [gossipUpdate, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- Mean vector $\overline{x} = \frac{1}{m}\sum_{i=1}^m x_i$ across the $m$ clients. -/
noncomputable def clientMean {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin m → E) : E := (m : ℝ)⁻¹ • ∑ i : Fin m, x i
theorem clientMean_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin m → E) : clientMean x = (m : ℝ)⁻¹ • ∑ i : Fin m, x i := by rfl
@[simp] theorem clientMean_zero {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    clientMean (0 : Fin m → E) = 0 := by simp [clientMean]
theorem clientMean_add {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x y : Fin m → E) : clientMean (x + y) = clientMean x + clientMean y := by
  simp [clientMean, Finset.sum_add_distrib, smul_add]
theorem clientMean_sub {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : Fin m → E) : clientMean (x - y) = clientMean x - clientMean y := by
  simp [clientMean, Finset.sum_sub_distrib, smul_sub]
theorem clientMean_smul {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (x : Fin m → E) : clientMean (fun i ↦ c • x i) = c • clientMean x := by
  rw [clientMean, clientMean, ← Finset.smul_sum, smul_comm]

/-- When all column sums of $W$ equal $1$, gossip aggregation preserves the client average. -/
theorem clientMean_gossipUpdate {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    (z : Fin m → E) : clientMean (gossipUpdate W z) = clientMean z := by
  unfold clientMean gossipUpdate; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [← Finset.sum_smul, hcol l, one_smul]

/-- Joint primal-dual multi-round execution state $(x^t, \hat{g}^{t-1})$ of DFedADMM. -/
noncomputable def dfedAdmmPair {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) : ℕ → (Fin m → E) × (Fin m → E)
  | 0 => (x₀, 0)
  | t + 1 =>
    let p := dfedAdmmPair W η_l lam K x₀ g t
    let xK : Fin m → E := fun i ↦ localPrimalIter η_l lam (p.1 i) (p.2 i) (g t i) K
    let gHatNext : Fin m → E := fun i ↦ dualUpdate lam (p.1 i) (xK i) (p.2 i)
    let z : Fin m → E := fun i ↦ preCommModel lam (xK i) (p.2 i)
    (gossipUpdate W z, gHatNext)

@[simp] theorem dfedAdmmPair_zero {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) :
    dfedAdmmPair W η_l lam K x₀ g 0 = (x₀, 0) := by rfl

@[simp] theorem dfedAdmmPair_succ {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    dfedAdmmPair W η_l lam K x₀ g (t + 1) =
      let p := dfedAdmmPair W η_l lam K x₀ g t
      let xK : Fin m → E := fun i ↦ localPrimalIter η_l lam (p.1 i) (p.2 i) (g t i) K
      (gossipUpdate W (fun i ↦ preCommModel lam (xK i) (p.2 i)),
        fun i ↦ dualUpdate lam (p.1 i) (xK i) (p.2 i)) := by rfl

/-- Client model vector $x^t = (x_1^t, \dots, x_m^t)$ at communication round $t$. -/
noncomputable def clientModel {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) : Fin m → E :=
  (dfedAdmmPair W η_l lam K x₀ g t).1

theorem clientModel_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    clientModel W η_l lam K x₀ g t = (dfedAdmmPair W η_l lam K x₀ g t).1 := by rfl

/-- Previous-round dual controller $\hat{g}^{t-1}$ available at the start of round $t$. -/
noncomputable def prevDualVar {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) : Fin m → E :=
  (dfedAdmmPair W η_l lam K x₀ g t).2

theorem prevDualVar_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    prevDualVar W η_l lam K x₀ g t = (dfedAdmmPair W η_l lam K x₀ g t).2 := by rfl

/-- Local iterate $x_{i,k}^t$ of client $i$ at local step $k$ in communication round $t$. -/
noncomputable def localIterModel {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) : E :=
  localPrimalIter η_l lam (clientModel W η_l lam K x₀ g t i)
    (prevDualVar W η_l lam K x₀ g t i) (g t i) k
theorem localIterModel_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) :
    localIterModel W η_l lam K x₀ g t i k =
      localPrimalIter η_l lam (clientModel W η_l lam K x₀ g t i)
        (prevDualVar W η_l lam K x₀ g t i) (g t i) k := by rfl
@[simp] theorem localIterModel_zero {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) :
    localIterModel W η_l lam K x₀ g t i 0 = clientModel W η_l lam K x₀ g t i := by rfl
@[simp] theorem localIterModel_succ {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) :
    localIterModel W η_l lam K x₀ g t i (k + 1) =
      localPrimalStep η_l lam (clientModel W η_l lam K x₀ g t i)
        (prevDualVar W η_l lam K x₀ g t i)
        (localIterModel W η_l lam K x₀ g t i k) (g t i k) := by rfl

/-- Normalized SAM perturbed model
$\breve{x}_{i,k}^t = x_{i,k}^t + \rho \frac{g_{i,k,1}^t}{\|g_{i,k,1}^t\|}$ at local step $k$ of
communication round $t$. -/
noncomputable def samEvalModel {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g₁ g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) : E :=
  samPerturb ρ (localIterModel W η_l lam K x₀ g t i k) (g₁ t i k)
theorem samEvalModel_def {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g₁ g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) :
    samEvalModel W η_l lam ρ K x₀ g₁ g t i k =
      samPerturb ρ (localIterModel W η_l lam K x₀ g t i k) (g₁ t i k) := by rfl
@[simp] theorem samEvalModel_zero_rho {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g₁ g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) :
    samEvalModel W η_l lam 0 K x₀ g₁ g t i k = localIterModel W η_l lam K x₀ g t i k := by
  simp [samEvalModel]

/-- Unnormalized SAM perturbed model $\breve{x}_{i,k}^t = x_{i,k}^t + \rho g_{i,k,1}^t$ at local
step $k$ of communication round $t$. -/
noncomputable def samEvalModelUnnorm {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g₁ g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) : E :=
  samPerturbUnnorm ρ (localIterModel W η_l lam K x₀ g t i k) (g₁ t i k)
theorem samEvalModelUnnorm_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g₁ g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) :
    samEvalModelUnnorm W η_l lam ρ K x₀ g₁ g t i k =
      samPerturbUnnorm ρ (localIterModel W η_l lam K x₀ g t i k) (g₁ t i k) := by rfl
@[simp] theorem samEvalModelUnnorm_zero_rho {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g₁ g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) (k : ℕ) :
    samEvalModelUnnorm W η_l lam 0 K x₀ g₁ g t i k = localIterModel W η_l lam K x₀ g t i k := by
  simp [samEvalModelUnnorm]

/-- Updated dual variable $\hat{g}_i^t$ of client $i$ at the end of round $t$. -/
noncomputable def dualVar {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) : E :=
  dualUpdate lam (clientModel W η_l lam K x₀ g t i)
    (localIterModel W η_l lam K x₀ g t i K) (prevDualVar W η_l lam K x₀ g t i)
theorem dualVar_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) :
    dualVar W η_l lam K x₀ g t i =
      dualUpdate lam (clientModel W η_l lam K x₀ g t i)
        (localIterModel W η_l lam K x₀ g t i K) (prevDualVar W η_l lam K x₀ g t i) := by rfl

/-- Pre-communication model $z_i^t = x_{i,K}^t - \lambda \hat{g}_i^{t-1}$ at round $t$. -/
noncomputable def preCommVar {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) : E :=
  preCommModel lam (localIterModel W η_l lam K x₀ g t i K) (prevDualVar W η_l lam K x₀ g t i)
theorem preCommVar_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) (i : Fin m) :
    preCommVar W η_l lam K x₀ g t i =
      preCommModel lam (localIterModel W η_l lam K x₀ g t i K)
        (prevDualVar W η_l lam K x₀ g t i) := by rfl

@[simp] theorem clientModel_zero {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) : clientModel W η_l lam K x₀ g 0 = x₀ := by rfl
@[simp] theorem prevDualVar_zero {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) : prevDualVar W η_l lam K x₀ g 0 = 0 := by rfl
@[simp] theorem clientModel_succ {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    clientModel W η_l lam K x₀ g (t + 1) =
      gossipUpdate W (preCommVar W η_l lam K x₀ g t) := by rfl
@[simp] theorem prevDualVar_succ {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    prevDualVar W η_l lam K x₀ g (t + 1) = dualVar W η_l lam K x₀ g t := by rfl

/-- Local primal trajectory driven constructively by a sample-gradient oracle `gradSample_i`,
perturbation rule `pert`, and ascent/descent minibatch sequences `ξ₁`, `ξ₂`. -/
noncomputable def localOracleIter {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) : ℕ → E
  | 0 => xInit
  | k + 1 =>
    let xk := localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k
    let g₁ := gradSample_i xk (ξ₁ k)
    let g := gradSample_i (pert ρ xk g₁) (ξ₂ k)
    localPrimalStep η_l lam xInit gHat xk g

@[simp] theorem localOracleIter_zero {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) :
    localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ 0 = xInit := by rfl

@[simp] theorem localOracleIter_succ {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) (k : ℕ) :
    localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ (k + 1) =
      let xk := localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k
      let g₁ := gradSample_i xk (ξ₁ k)
      let g := gradSample_i (pert ρ xk g₁) (ξ₂ k)
      localPrimalStep η_l lam xInit gHat xk g := by rfl

/-- Ascent stochastic gradient generated along `localOracleIter`. -/
noncomputable def localOracleAscentGrad {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) (k : ℕ) : E :=
  gradSample_i (localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k) (ξ₁ k)

theorem localOracleAscentGrad_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) (k : ℕ) :
    localOracleAscentGrad pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k =
      gradSample_i (localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k) (ξ₁ k) := by
  rfl

/-- Descent stochastic gradient generated along `localOracleIter`. -/
noncomputable def localOracleDescentGrad {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) (k : ℕ) : E :=
  let xk := localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k
  gradSample_i (pert ρ xk (gradSample_i xk (ξ₁ k))) (ξ₂ k)

theorem localOracleDescentGrad_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) (k : ℕ) :
    localOracleDescentGrad pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k =
      let xk := localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k
      gradSample_i (pert ρ xk (gradSample_i xk (ξ₁ k))) (ξ₂ k) := by rfl

/-- `localOracleIter` coincides with `localPrimalIter` fed with `localOracleDescentGrad`. -/
theorem localOracleIter_eq_localPrimalIter {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample_i : E → Ξ → E) (η_l lam ρ : ℝ)
    (xInit gHat : E) (ξ₁ ξ₂ : ℕ → Ξ) (k : ℕ) :
    localOracleIter pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂ k =
      localPrimalIter η_l lam xInit gHat
        (localOracleDescentGrad pert gradSample_i η_l lam ρ xInit gHat ξ₁ ξ₂) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [localOracleIter, localOracleDescentGrad, ← ih]

/-- Multi-round primal-dual execution driven constructively by stochastic gradient oracle
`gradSample` and minibatch sequences `ε₁`, `ε₂`. -/
noncomputable def dfedAdmmOraclePair {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) : ℕ → (Fin m → E) × (Fin m → E)
  | 0 => (x₀, 0)
  | t + 1 =>
    let p := dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t
    let xK : Fin m → E := fun i ↦
      localOracleIter pert (gradSample i) η_l lam ρ (p.1 i) (p.2 i) (ε₁ t i) (ε₂ t i) K
    let gHatNext : Fin m → E := fun i ↦ dualUpdate lam (p.1 i) (xK i) (p.2 i)
    let z : Fin m → E := fun i ↦ preCommModel lam (xK i) (p.2 i)
    (gossipUpdate W z, gHatNext)

@[simp] theorem dfedAdmmOraclePair_zero {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) :
    dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ 0 = (x₀, 0) := by rfl

@[simp] theorem dfedAdmmOraclePair_succ {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) :
    dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ (t + 1) =
      let p := dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t
      let xK : Fin m → E := fun i ↦
        localOracleIter pert (gradSample i) η_l lam ρ (p.1 i) (p.2 i) (ε₁ t i) (ε₂ t i) K
      (gossipUpdate W (fun i ↦ preCommModel lam (xK i) (p.2 i)),
        fun i ↦ dualUpdate lam (p.1 i) (xK i) (p.2 i)) := by rfl

/-- Ascent stochastic gradients generated by `dfedAdmmOraclePair`. -/
noncomputable def dfedAdmmOracleAscentGrad {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) (i : Fin m) (k : ℕ) : E :=
  let p := dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t
  localOracleAscentGrad pert (gradSample i) η_l lam ρ (p.1 i) (p.2 i) (ε₁ t i) (ε₂ t i) k

theorem dfedAdmmOracleAscentGrad_def {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) (i : Fin m) (k : ℕ) :
    dfedAdmmOracleAscentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t i k =
      let p := dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t
      localOracleAscentGrad pert (gradSample i) η_l lam ρ (p.1 i) (p.2 i) (ε₁ t i) (ε₂ t i) k := by
  rfl

/-- Descent stochastic gradients generated by `dfedAdmmOraclePair`. -/
noncomputable def dfedAdmmOracleDescentGrad {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) (i : Fin m) (k : ℕ) : E :=
  let p := dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t
  localOracleDescentGrad pert (gradSample i) η_l lam ρ (p.1 i) (p.2 i) (ε₁ t i) (ε₂ t i) k

theorem dfedAdmmOracleDescentGrad_def {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) (i : Fin m) (k : ℕ) :
    dfedAdmmOracleDescentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t i k =
      let p := dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t
      localOracleDescentGrad pert (gradSample i) η_l lam ρ (p.1 i) (p.2 i) (ε₁ t i) (ε₂ t i) k := by
  rfl

/-- The oracle-driven multi-round trajectory coincides with `dfedAdmmPair` fed with its induced
descent gradients `dfedAdmmOracleDescentGrad`. -/
theorem dfedAdmmOraclePair_eq_dfedAdmmPair {m : ℕ} {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (pert : ℝ → E → E → E) (gradSample : Fin m → E → Ξ → E)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam ρ : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) :
    dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t =
      dfedAdmmPair W η_l lam K x₀
        (dfedAdmmOracleDescentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [dfedAdmmOraclePair, dfedAdmmPair]
    have hK : ∀ i : Fin m,
        localOracleIter pert (gradSample i) η_l lam ρ
          ((dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t).1 i)
          ((dfedAdmmOraclePair pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t).2 i)
          (ε₁ t i) (ε₂ t i) K =
        localPrimalIter η_l lam
          ((dfedAdmmPair W η_l lam K x₀
            (dfedAdmmOracleDescentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂) t).1 i)
          ((dfedAdmmPair W η_l lam K x₀
            (dfedAdmmOracleDescentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂) t).2 i)
          (dfedAdmmOracleDescentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t i) K := by
      intro i
      rw [localOracleIter_eq_localPrimalIter]
      change localPrimalIter η_l lam _ _
        (dfedAdmmOracleDescentGrad pert gradSample W η_l lam ρ K x₀ ε₁ ε₂ t i) K = _
      rw [ih]
    simp_rw [hK, ih]

/-- Setting $\rho = 0$ in normalized DFedADMM-SAM makes the oracle trajectory independent of the
ascent minibatches `ε₁`, recovering DFedADMM. -/
theorem dfedAdmmOraclePair_samPerturb_zero_rho {m : ℕ} {E Ξ : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E]
    (gradSample : Fin m → E → Ξ → E) (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (ε₁ ε₁' ε₂ : ℕ → Fin m → ℕ → Ξ) (t : ℕ) :
    dfedAdmmOraclePair samPerturb gradSample W η_l lam 0 K x₀ ε₁ ε₂ t =
      dfedAdmmOraclePair samPerturb gradSample W η_l lam 0 K x₀ ε₁' ε₂ t := by
  have hiter : ∀ (i : Fin m) (xInit gHat : E) (a a' b : ℕ → Ξ) (k : ℕ),
      localOracleIter samPerturb (gradSample i) η_l lam 0 xInit gHat a b k =
        localOracleIter samPerturb (gradSample i) η_l lam 0 xInit gHat a' b k := by
    intro i xInit gHat a a' b k
    induction k with
    | zero => rfl
    | succ k ih => simp [localOracleIter, ih]
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [dfedAdmmOraclePair]
    rw [ih]
    simp_rw [fun i ↦ hiter i _ _ (ε₁ t i) (ε₁' t i) (ε₂ t i) K]

/-- Averaged client model $\overline{x^t} = \frac{1}{m}\sum_{i=1}^m x_i^t$ at round $t$. -/
noncomputable def avgModel {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) : E :=
  clientMean (clientModel W η_l lam K x₀ g t)
theorem avgModel_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    avgModel W η_l lam K x₀ g t = clientMean (clientModel W η_l lam K x₀ g t) := by rfl

/-- Auxiliary sequence $w^t = \overline{x^t} - \lambda \frac{1 - \gamma}{\gamma}
\frac{1}{m}\sum_{i=1}^m \hat{g}_i^{t-1}$. -/
noncomputable def auxSeqW {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) : E :=
  avgModel W η_l lam K x₀ g t -
    (lam * ((1 - totalWeight η_l lam K) / totalWeight η_l lam K)) •
      clientMean (prevDualVar W η_l lam K x₀ g t)
theorem auxSeqW_def {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    auxSeqW W η_l lam K x₀ g t =
      avgModel W η_l lam K x₀ g t -
        (lam * ((1 - totalWeight η_l lam K) / totalWeight η_l lam K)) •
          clientMean (prevDualVar W η_l lam K x₀ g t) := by rfl
@[simp] theorem auxSeqW_zero {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) :
    auxSeqW W η_l lam K x₀ g 0 = avgModel W η_l lam K x₀ g 0 := by simp [auxSeqW]

/-- Step of the averaged client model $\overline{x^{t+1}} - \overline{x^t}$. -/
theorem avgModel_succ_sub_eq {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    (η_l : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    avgModel W η_l lam K x₀ g (t + 1) - avgModel W η_l lam K x₀ g t =
      -(lam • clientMean (dualVar W η_l lam K x₀ g t)) := by
  simp only [avgModel, clientModel_succ, clientMean_gossipUpdate hcol, ← clientMean_sub]
  have hdiff : preCommVar W η_l lam K x₀ g t - clientModel W η_l lam K x₀ g t =
      fun i ↦ -(lam • dualVar W η_l lam K x₀ g t i) := by
    ext i; exact preCommModel_sub_init_eq lam hlam _ _ _
  rw [hdiff]; simp only [clientMean, Finset.sum_neg_distrib, smul_neg, ← Finset.smul_sum]
  rw [smul_comm]

/-- Auxiliary sequence representation in terms of $\overline{x^{t+1}} - \overline{x^t}$. -/
theorem auxSeqW_succ_eq_add_sub {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    (η_l : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    auxSeqW W η_l lam K x₀ g (t + 1) =
      avgModel W η_l lam K x₀ g (t + 1) +
        ((1 - totalWeight η_l lam K) / totalWeight η_l lam K) •
          (avgModel W η_l lam K x₀ g (t + 1) - avgModel W η_l lam K x₀ g t) := by
  rw [auxSeqW, prevDualVar_succ, avgModel_succ_sub_eq hcol η_l hlam K x₀ g t,
    smul_neg, ← sub_eq_add_neg, smul_smul, mul_comm]

/-- Auxiliary sequence SGD-type recursion for $w^{t+1}$. -/
theorem auxSeqW_succ_eq {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    (η_l : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {K : ℕ} (hγ : totalWeight η_l lam K ≠ 0)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    auxSeqW W η_l lam K x₀ g (t + 1) =
      auxSeqW W η_l lam K x₀ g t -
        lam • clientMean (fun i ↦
          ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / totalWeight η_l lam K) • g t i k) := by
  have hstep := avgModel_succ_sub_eq hcol η_l hlam K x₀ g t
  have hdual : dualVar W η_l lam K x₀ g t =
      (fun i ↦ (1 - totalWeight η_l lam K) • prevDualVar W η_l lam K x₀ g t i) +
        (fun i ↦ totalWeight η_l lam K •
          ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / totalWeight η_l lam K) • g t i k) := by
    ext i; exact dualUpdate_localPrimalIter_eq_normalized η_l lam hlam hγ _ _ _
  have hmean_dual : clientMean (dualVar W η_l lam K x₀ g t) =
      (1 - totalWeight η_l lam K) • clientMean (prevDualVar W η_l lam K x₀ g t) +
        totalWeight η_l lam K • clientMean (fun i ↦
          ∑ k ∈ Finset.range K,
            (localWeight η_l lam K k / totalWeight η_l lam K) • g t i k) := by
    rw [hdual, clientMean_add, clientMean_smul, clientMean_smul]
  set γ := totalWeight η_l lam K
  set u := clientMean (prevDualVar W η_l lam K x₀ g t)
  set v := clientMean (fun i ↦ ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) • g t i k)
  have havg : avgModel W η_l lam K x₀ g (t + 1) =
      avgModel W η_l lam K x₀ g t - (lam * (1 - γ)) • u - (lam * γ) • v := by
    have h1 : avgModel W η_l lam K x₀ g (t + 1) =
        avgModel W η_l lam K x₀ g t - lam • clientMean (dualVar W η_l lam K x₀ g t) := by
      rw [sub_eq_iff_eq_add.mp hstep]; module
    rw [h1, hmean_dual, smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub]
  rw [auxSeqW, auxSeqW, prevDualVar_succ, hmean_dual, havg]
  have hc1 : lam * (1 - γ) + lam * ((1 - γ) / γ) * (1 - γ) = lam * ((1 - γ) / γ) := by
    field_simp [hγ]; ring
  have hc2 : lam * γ + lam * ((1 - γ) / γ) * γ = lam := by field_simp [hγ]; ring
  rw [smul_add, smul_smul, smul_smul]
  calc
    avgModel W η_l lam K x₀ g t - (lam * (1 - γ)) • u - (lam * γ) • v -
        ((lam * ((1 - γ) / γ) * (1 - γ)) • u + (lam * ((1 - γ) / γ) * γ) • v) =
      avgModel W η_l lam K x₀ g t -
        (lam * (1 - γ) + lam * ((1 - γ) / γ) * (1 - γ)) • u -
        (lam * γ + lam * ((1 - γ) / γ) * γ) • v := by rw [add_smul, add_smul]; module
    _ = avgModel W η_l lam K x₀ g t - (lam * ((1 - γ) / γ)) • u - lam • v := by rw [hc1, hc2]

end Papers.arxiv_2308_08290
