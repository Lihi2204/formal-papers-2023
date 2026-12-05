module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2303_00032.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# FedMoD Convergence Assumptions, Consensus Deviation, and Weighted Frobenius Identity

Formalization of Assumptions 1--3 (`L`-smoothness of global weighted loss, martingale-difference
stochastic gradient noise, and bounded gradient heterogeneity) and the weighted consensus
deviation / Frobenius matrix identity from Section III-D of `arXiv:2303.00032v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00032.hasLipschitzGrad_weightedLoss`: convex combinations of `L`-smooth
  local objectives satisfy `TauCeti.HasLipschitzGrad` with gradient given by `weightedModelAvg`.
* `Papers.arxiv_2303_00032.HasClientNoiseAssumptions`: unbiased martingale-difference stochastic
  gradient noise, bounded second moment `σ ^ 2`, and zero cross-client noise correlation.
* `Papers.arxiv_2303_00032.HasBoundedGradHeterogeneity`: bounded non-IID gradient heterogeneity
  `κ` across participating devices, with heterogeneity drift bounds
  `weighted_heterogeneity_drift_le` and `norm_gradFu_sub_gradF_le`.
* `Papers.arxiv_2303_00032.consensusDeviation`, `Papers.arxiv_2303_00032.consensusMatrix`,
  `Papers.arxiv_2303_00032.weightedFrobeniusSq`,
  `Papers.arxiv_2303_00032.weightedFrobeniusSq_sub_consensusMatrix`,
  `Papers.arxiv_2303_00032.diagonal_consensus_matrix_ne_consensusDeviation`: Hilbert-space
  weighted consensus deviation and its exact algebraic identity with the `m`-weighted squared
  Frobenius norm of `W * (1 - M)`.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):

* Section III-D, Assumptions 1--3 (, lines 527--536): `hasLipschitzGrad_weightedLoss`,
  `HasClientNoiseAssumptions`, `HasBoundedGradHeterogeneity`, `weighted_heterogeneity_drift_le`,
  `norm_gradFu_sub_gradF_le`.
* Section III-D, Lemma 1 setup (, lines 553--556): `consensusDeviation`,
  `consensusMatrix`, `weightedFrobeniusSq`, `weightedFrobeniusSq_sub_consensusMatrix`.

## Formalization notes

* Section III-D, line 555 writes $\mathbf{M} = \mathbf{m}\mathbf{I}^T$ and omits the exponent `2`
  on $\lVert \mathbf{X} \rVert_{\mathbf{M}}^2 = \sum_{i,j} m_{i,j} |x_{i,j}|^2$; the consensus
  projection matrix is $\mathbf{M} = \mathbf{m}\mathbf{1}^T$ (`consensusMatrix`), whose weighted
  squared Frobenius norm matches `consensusDeviation` (`weightedFrobeniusSq_sub_consensusMatrix`),
  whereas `Matrix.diagonal m` is nonzero on synchronized client vectors
  (`diagonal_consensus_matrix_ne_consensusDeviation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00032

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Section III-D: Smoothness, Stochastic Gradient Noise, and Gradient Heterogeneity -/

/-- Convex combinations of `L`-smooth local losses `Fu u` (`u ∈ Uinv`) with nonnegative weights
summing to `1` are `L`-smooth with gradient `w ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u w)`. -/
theorem hasLipschitzGrad_weightedLoss {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Uinv : Finset U} {m : U → ℝ} {Fu : U → E → ℝ} {gradFu : U → E → E}
    {L : ℝ} (hL : 0 ≤ L) (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u) (hm_sum : ∑ u ∈ Uinv, m u = 1)
    (hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u)) :
    TauCeti.HasLipschitzGrad L (weightedLoss Uinv m Fu)
      (fun w ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u w)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hderiv :
        HasFDerivAt (∑ u ∈ Uinv, m u • Fu u)
          (∑ u ∈ Uinv, m u • innerSL ℝ (gradFu u x)) x :=
      HasFDerivAt.sum fun u hu ↦ ((hsmooth u hu).hasFDerivAt x).const_smul (m u)
    have hlin :
        (∑ u ∈ Uinv, m u • innerSL ℝ (gradFu u x)) =
          innerSL ℝ (weightedModelAvg Uinv m (fun u ↦ gradFu u x)) := by
      ext v
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        innerSL_apply_apply, smul_eq_mul, weightedModelAvg_def, sum_inner,
        real_inner_smul_left]
    have hfun : weightedLoss Uinv m Fu = ∑ u ∈ Uinv, m u • Fu u := by
      ext w
      simp [weightedLoss_def]
    rw [hfun, ← hlin]
    exact hderiv
  · rw [weightedModelAvg_def, weightedModelAvg_def, ← Finset.sum_sub_distrib]
    calc
      ‖∑ u ∈ Uinv, (m u • gradFu u x - m u • gradFu u y)‖
        ≤ ∑ u ∈ Uinv, ‖m u • (gradFu u x - gradFu u y)‖ := by
          simpa only [smul_sub] using norm_sum_le Uinv fun u ↦ m u • (gradFu u x - gradFu u y)
      _ = ∑ u ∈ Uinv, m u * ‖gradFu u x - gradFu u y‖ := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hm_nonneg u hu)]
      _ ≤ ∑ u ∈ Uinv, m u * (L * ‖x - y‖) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hsmooth u hu).lipschitz x y) (hm_nonneg u hu)
      _ = L * ‖x - y‖ := by
          rw [← Finset.sum_mul, hm_sum, one_mul]

/-- Unbiased martingale-difference stochastic gradient noise, bounded second moment `σ ^ 2`, and
pairwise zero cross-user noise correlation for local iterates `w` and stochastic gradients `g` over
a filtered probability space `(Ω, ℱ, μ)`. -/
def HasClientNoiseAssumptions {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (Uinv : Finset U) (gradFu : U → E → E)
    (w g : ℕ → U → Ω → E) (σ : ℝ) : Prop :=
  (∀ t u, u ∈ Uinv → StronglyMeasurable[ℱ t] (w t u)) ∧
  (∀ t u, u ∈ Uinv → MemLp (w t u) 2 μ) ∧
  (∀ t u, u ∈ Uinv → StronglyMeasurable[ℱ (t + 1)] (g t u)) ∧
  (∀ t u, u ∈ Uinv → MemLp (g t u) 2 μ) ∧
  (∀ u ∈ Uinv, IsMartingaleDifference (fun t ω ↦ g t u ω - gradFu u (w t u ω)) ℱ μ) ∧
  (∀ t u, u ∈ Uinv → ∫ ω, ‖g t u ω - gradFu u (w t u ω)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
  (∀ t, Set.Pairwise (Uinv : Set U) fun u v ↦
    ∫ ω, ⟪g t u ω - gradFu u (w t u ω), g t v ω - gradFu v (w t v ω)⟫ ∂μ = 0)

theorem hasClientNoiseAssumptions_def {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (Uinv : Finset U) (gradFu : U → E → E)
    (w g : ℕ → U → Ω → E) (σ : ℝ) :
    HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ =
      ((∀ t u, u ∈ Uinv → StronglyMeasurable[ℱ t] (w t u)) ∧
        (∀ t u, u ∈ Uinv → MemLp (w t u) 2 μ) ∧
        (∀ t u, u ∈ Uinv → StronglyMeasurable[ℱ (t + 1)] (g t u)) ∧
        (∀ t u, u ∈ Uinv → MemLp (g t u) 2 μ) ∧
        (∀ u ∈ Uinv, IsMartingaleDifference (fun t ω ↦ g t u ω - gradFu u (w t u ω)) ℱ μ) ∧
        (∀ t u, u ∈ Uinv → ∫ ω, ‖g t u ω - gradFu u (w t u ω)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
        (∀ t, Set.Pairwise (Uinv : Set U) fun u v ↦
          ∫ ω, ⟪g t u ω - gradFu u (w t u ω), g t v ω - gradFu v (w t v ω)⟫ ∂μ = 0)) := by
  rfl

@[simp]
theorem hasClientNoiseAssumptions_iff {U Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {Uinv : Finset U} {gradFu : U → E → E}
    {w g : ℕ → U → Ω → E} {σ : ℝ} :
    HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ ↔
      (∀ t u, u ∈ Uinv → StronglyMeasurable[ℱ t] (w t u)) ∧
        (∀ t u, u ∈ Uinv → MemLp (w t u) 2 μ) ∧
        (∀ t u, u ∈ Uinv → StronglyMeasurable[ℱ (t + 1)] (g t u)) ∧
        (∀ t u, u ∈ Uinv → MemLp (g t u) 2 μ) ∧
        (∀ u ∈ Uinv, IsMartingaleDifference (fun t ω ↦ g t u ω - gradFu u (w t u ω)) ℱ μ) ∧
        (∀ t u, u ∈ Uinv → ∫ ω, ‖g t u ω - gradFu u (w t u ω)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
        (∀ t, Set.Pairwise (Uinv : Set U) fun u v ↦
          ∫ ω, ⟪g t u ω - gradFu u (w t u ω), g t v ω - gradFu v (w t v ω)⟫ ∂μ = 0) := by
  rfl

/-- Bounded non-IID gradient heterogeneity `κ > 0`: every participant's local gradient deviates
from the `m`-weighted global gradient by at most `κ` in norm. -/
def HasBoundedGradHeterogeneity {U E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Uinv : Finset U) (m : U → ℝ) (gradFu : U → E → E) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ u ∈ Uinv, ∀ w : E,
    ‖gradFu u w - weightedModelAvg Uinv m (fun v ↦ gradFu v w)‖ ≤ κ

theorem hasBoundedGradHeterogeneity_def {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Uinv : Finset U) (m : U → ℝ) (gradFu : U → E → E) (κ : ℝ) :
    HasBoundedGradHeterogeneity Uinv m gradFu κ =
      (0 < κ ∧ ∀ u ∈ Uinv, ∀ w : E,
        ‖gradFu u w - weightedModelAvg Uinv m (fun v ↦ gradFu v w)‖ ≤ κ) := by
  rfl

@[simp]
theorem hasBoundedGradHeterogeneity_iff {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Uinv : Finset U} {m : U → ℝ} {gradFu : U → E → E} {κ : ℝ} :
    HasBoundedGradHeterogeneity Uinv m gradFu κ ↔
      0 < κ ∧ ∀ u ∈ Uinv, ∀ w : E,
        ‖gradFu u w - weightedModelAvg Uinv m (fun v ↦ gradFu v w)‖ ≤ κ := by
  rfl

/-- Under `HasBoundedGradHeterogeneity`, the `m`-weighted squared gradient drift at any synchronized
model `uBar` is bounded by `κ ^ 2`. -/
theorem weighted_heterogeneity_drift_le {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Uinv : Finset U} {m : U → ℝ} {gradFu : U → E → E} {κ : ℝ}
    (hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u) (hm_sum : ∑ u ∈ Uinv, m u = 1)
    (hhet : HasBoundedGradHeterogeneity Uinv m gradFu κ) (uBar : E) :
    ∑ u ∈ Uinv, m u * ‖gradFu u uBar - weightedModelAvg Uinv m (fun v ↦ gradFu v uBar)‖ ^ 2 ≤
      κ ^ 2 := by
  rw [hasBoundedGradHeterogeneity_iff] at hhet
  calc
    ∑ u ∈ Uinv, m u * ‖gradFu u uBar - weightedModelAvg Uinv m (fun v ↦ gradFu v uBar)‖ ^ 2
      ≤ ∑ u ∈ Uinv, m u * κ ^ 2 := by
        refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (hm_nonneg u hu)
        exact pow_le_pow_left₀ (norm_nonneg _) (hhet.2 u hu uBar) 2
    _ = κ ^ 2 := by rw [← Finset.sum_mul, hm_sum, one_mul]

/-- Combining `L`-smoothness of `Fu u` with `HasBoundedGradHeterogeneity`, the deviation of a local
gradient `gradFu u w` from the global gradient at `uBar` is at most `L * ‖w - uBar‖ + κ`. -/
theorem norm_gradFu_sub_gradF_le {U E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Uinv : Finset U} {m : U → ℝ} {Fu : U → E → ℝ} {gradFu : U → E → E} {L κ : ℝ}
    {u : U} (hu : u ∈ Uinv) (hsmooth : TauCeti.HasLipschitzGrad L (Fu u) (gradFu u))
    (hhet : HasBoundedGradHeterogeneity Uinv m gradFu κ) (w uBar : E) :
    ‖gradFu u w - weightedModelAvg Uinv m (fun v ↦ gradFu v uBar)‖ ≤ L * ‖w - uBar‖ + κ := by
  rw [hasBoundedGradHeterogeneity_iff] at hhet
  calc
    ‖gradFu u w - weightedModelAvg Uinv m (fun v ↦ gradFu v uBar)‖
      = ‖(gradFu u w - gradFu u uBar) +
          (gradFu u uBar - weightedModelAvg Uinv m (fun v ↦ gradFu v uBar))‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖gradFu u w - gradFu u uBar‖ +
          ‖gradFu u uBar - weightedModelAvg Uinv m (fun v ↦ gradFu v uBar)‖ :=
        norm_add_le _ _
    _ ≤ L * ‖w - uBar‖ + κ := add_le_add (hsmooth.lipschitz w uBar) (hhet.2 u hu uBar)

/-! ### Weighted Consensus Deviation and Weighted Frobenius Matrix Identity -/

/-- Weighted Hilbert-space consensus deviation
`∑ u ∈ Uinv, m u * ‖w u - weightedModelAvg Uinv m w‖ ^ 2`. -/
def consensusDeviation {U E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Uinv : Finset U) (m : U → ℝ) (w : U → E) : ℝ :=
  ∑ u ∈ Uinv, m u * ‖w u - weightedModelAvg Uinv m w‖ ^ 2

theorem consensusDeviation_def {U E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Uinv : Finset U) (m : U → ℝ) (w : U → E) :
    consensusDeviation Uinv m w = ∑ u ∈ Uinv, m u * ‖w u - weightedModelAvg Uinv m w‖ ^ 2 := by
  rfl

/-- When all participants `u ∈ Uinv` hold the same vector `uBar` and weights sum to `1`, the
consensus deviation vanishes identically. -/
theorem consensusDeviation_eq_zero_of_eq {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Uinv : Finset U} {m : U → ℝ} (hm_sum : ∑ u ∈ Uinv, m u = 1)
    {w : U → E} {uBar : E} (hw : ∀ u ∈ Uinv, w u = uBar) :
    consensusDeviation Uinv m w = 0 := by
  have havg : weightedModelAvg Uinv m w = uBar := by
    rw [weightedModelAvg_def]
    calc
      ∑ u ∈ Uinv, m u • w u = ∑ u ∈ Uinv, m u • uBar :=
        Finset.sum_congr rfl fun u hu ↦ by rw [hw u hu]
      _ = (∑ u ∈ Uinv, m u) • uBar := Finset.sum_smul.symm
      _ = uBar := by rw [hm_sum, one_smul]
  rw [consensusDeviation_def, havg]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [hw u hu, sub_self, norm_zero]
  ring

/-- Column-averaging consensus matrix `M = m 1ᵀ` (`Matrix.of fun u _ ↦ m u`) on a finite
participant type. -/
def consensusMatrix {U : Type*} (m : U → ℝ) : Matrix U U ℝ :=
  Matrix.of fun u _ ↦ m u

theorem consensusMatrix_def {U : Type*} (m : U → ℝ) :
    consensusMatrix m = Matrix.of fun u _ ↦ m u := by
  rfl

@[simp]
theorem consensusMatrix_apply {U : Type*} (m : U → ℝ) (u v : U) :
    consensusMatrix m u v = m u := by
  rfl

/-- Weighted squared Frobenius norm `∑ i, ∑ u, m u * (X i u) ^ 2` of a `(Fin d) × U` parameter
matrix `X`. -/
def weightedFrobeniusSq {U : Type*} [Fintype U] {d : ℕ} (m : U → ℝ)
    (X : Matrix (Fin d) U ℝ) : ℝ :=
  ∑ i : Fin d, ∑ u : U, m u * (X i u) ^ 2

theorem weightedFrobeniusSq_def {U : Type*} [Fintype U] {d : ℕ} (m : U → ℝ)
    (X : Matrix (Fin d) U ℝ) :
    weightedFrobeniusSq m X = ∑ i : Fin d, ∑ u : U, m u * (X i u) ^ 2 := by
  rfl

/-- Exact algebraic equivalence between the `m`-weighted squared Frobenius norm of
`W * (1 - consensusMatrix m)` and the Euclidean `consensusDeviation` of the column vectors of
`W`. -/
theorem weightedFrobeniusSq_sub_consensusMatrix {U : Type*} [Fintype U] [DecidableEq U] {d : ℕ}
    (m : U → ℝ) (W : Matrix (Fin d) U ℝ) :
    weightedFrobeniusSq m (W * (1 - consensusMatrix m)) =
      consensusDeviation Finset.univ m (fun u ↦ WithLp.toLp 2 (fun i ↦ W i u)) := by
  rw [weightedFrobeniusSq_def, consensusDeviation_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry :
      (W * ((1 : Matrix U U ℝ) - consensusMatrix m)) i u = W i u - ∑ v : U, m v * W i v := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [consensusMatrix_apply, mul_comm]
  have hcoord :
      (WithLp.toLp 2 (fun j ↦ W j u) -
        weightedModelAvg Finset.univ m (fun v ↦ WithLp.toLp 2 (fun j ↦ W j v))).ofLp i =
        W i u - ∑ v : U, m v * W i v := by
    simp [weightedModelAvg_def]
  rw [hentry, Real.norm_eq_abs, sq_abs, hcoord]

/-- Concrete 2-user witness showing that interpreting `M = m I^T` as `Matrix.diagonal m` gives a
nonzero weighted Frobenius norm (`1 / 4 ≠ 0`) on synchronized models `w₀ = w₁ = 1`, whereas
`consensusMatrix m` (`m 1ᵀ`) yields `0 = consensusDeviation`. -/
theorem diagonal_consensus_matrix_ne_consensusDeviation :
    let m : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    weightedFrobeniusSq m (W * (1 - consensusMatrix m)) = 0 ∧
      weightedFrobeniusSq m (W * (1 - Matrix.diagonal m)) = 1 / 4 := by
  intro m W
  have hzero : weightedFrobeniusSq m (W * (1 - consensusMatrix m)) = 0 := by
    rw [weightedFrobeniusSq_sub_consensusMatrix]
    refine consensusDeviation_eq_zero_of_eq (uBar := WithLp.toLp 2 ![1])
      (by simp [m]) (fun u _ ↦ ?_)
    fin_cases u <;> ext i <;> fin_cases i <;> rfl
  have hdiag : weightedFrobeniusSq m (W * (1 - Matrix.diagonal m)) = 1 / 4 := by
    simp only [weightedFrobeniusSq_def, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    norm_num [m, W]
  exact ⟨hzero, hdiag⟩

end Papers.arxiv_2303_00032
