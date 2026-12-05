module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Papers.arxiv_2307_03529.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import CslibFrontier.Crypto.Game.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Moments.SubExponential
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Symmetric Bernoulli Matrix Sensing and Restricted Isometry Property (Matrix RIP)

Defines the linear matrix sensing operator `matSensingOp`, its adjoint `matSensingAdjoint`,
rank-`r` Matrix RIP (`IsMatRIP`), and the scaled `± 1 / √α` symmetric Bernoulli sensing family
`bernoulliSensingOp` with product measure `bernoulliMeasure`, proving non-asymptotic rank-`q`
Matrix RIP (`bernoulliMatrix_isMatRIP_compl_le`, `bernoulliMatrix_isMatRIP`) via volumetric
covering numbers and centered squared sub-Gaussian Bernstein concentration.
-/

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD
open scoped NNReal ENNReal BigOperators Matrix InnerProductSpace
open Cslib Cslib.Crypto

namespace Papers.arxiv_2307_03529

public section

/-! ### Part 0: Spectral-Operator Covering Net Helper (Isolated `L2Operator` Scope) -/

section L2OpNet

open scoped Matrix.Norms.L2Operator

private theorem exists_l2Op_net (n q : ℕ) (η : ℝ≥0) (hη : η ≠ 0) :
    ∃ N : Finset (Matrix (Fin n) (Fin q) ℝ),
      (∀ U ∈ N, spectralOpNorm U ≤ 1) ∧
      (∀ U : Matrix (Fin n) (Fin q) ℝ, spectralOpNorm U ≤ 1 →
        ∃ U' ∈ N, spectralOpNorm (U - U') ≤ (η : ℝ)) ∧
      (N.card : ℝ) ≤ (1 + 2 / (η : ℝ)) ^ (n * q) := by
  have hfin : Module.finrank ℝ (Matrix (Fin n) (Fin q) ℝ) = n * q := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := Matrix (Fin n) (Fin q) ℝ) (A := Metric.closedBall 0 1) (x := 0) (r := 1)
      hη Set.Subset.rfl
  refine ⟨N, fun U hU ↦ ?_, fun U hU ↦ ?_, ?_⟩
  · have hmem : U ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin q) ℝ) 1 := hN_sub hU
    simpa [Metric.mem_closedBall, dist_zero_right, spectralOpNorm_eq_l2OpNorm] using hmem
  · have hmem : U ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin q) ℝ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, spectralOpNorm_eq_l2OpNorm] using hU
    obtain ⟨U', hU', hle⟩ := hN_cov.exists_norm_sub_le hmem
    exact ⟨U', hU', by simpa [spectralOpNorm_eq_l2OpNorm] using hle⟩
  · simpa [hfin, mul_one] using hN_card

end L2OpNet

/-! ### Part 1: Matrix Sensing Operator and Symmetric Bernoulli Matrix RIP -/

section BernoulliRIP

open scoped Matrix.Norms.Frobenius

/-- Linear matrix sensing operator `𝒜(M)_t = ⟪A t, M⟫_F` under the Frobenius inner product. -/
@[expose] noncomputable def matSensingOp {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (M : Matrix n₁ n₂ ℝ) : ι → ℝ :=
  fun t ↦ ⟪A t, M⟫_ℝ

/-- Formal adjoint `𝒜^*(y) = ∑ t, y t • A t` of `matSensingOp A`. -/
@[expose] def matSensingAdjoint {ι n₁ n₂ : Type*} [Fintype ι]
    (A : ι → Matrix n₁ n₂ ℝ) (y : ι → ℝ) : Matrix n₁ n₂ ℝ :=
  ∑ t : ι, y t • A t

theorem matSensingOp_apply {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (M : Matrix n₁ n₂ ℝ) (t : ι) :
    matSensingOp A M t = ⟪A t, M⟫_ℝ := rfl

theorem matSensingOp_zero {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) : matSensingOp A 0 = 0 := by
  ext t; simp [matSensingOp_apply]

theorem matSensingOp_add {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (M₁ M₂ : Matrix n₁ n₂ ℝ) :
    matSensingOp A (M₁ + M₂) = matSensingOp A M₁ + matSensingOp A M₂ := by
  ext t; simp [matSensingOp_apply, inner_add_right]

theorem matSensingOp_sub {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (M₁ M₂ : Matrix n₁ n₂ ℝ) :
    matSensingOp A (M₁ - M₂) = matSensingOp A M₁ - matSensingOp A M₂ := by
  ext t; simp [matSensingOp_apply, inner_sub_right]

theorem matSensingOp_smul {ι n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (c : ℝ) (M : Matrix n₁ n₂ ℝ) :
    matSensingOp A (c • M) = c • matSensingOp A M := by
  ext t
  simp only [matSensingOp_apply, Pi.smul_apply, smul_eq_mul]
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_comm]

theorem inner_matSensingOp_eq_frobenius_inner {ι n₁ n₂ : Type*}
    [Fintype ι] [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (y : ι → ℝ) (M : Matrix n₁ n₂ ℝ) :
    y ⬝ᵥ matSensingOp A M = ⟪matSensingAdjoint A y, M⟫_ℝ := by
  simp only [dotProduct, matSensingOp_apply, matSensingAdjoint, sum_inner,
    Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial]

/-- Rank-`r` Matrix Restricted Isometry Property (RIP) with distortion `δ ≥ 0`: for every matrix
`M` with `M.rank ≤ r`, `(1 - δ) ‖M‖_F² ≤ ‖𝒜(M)‖₂² ≤ (1 + δ) ‖M‖_F²`. -/
@[expose] def IsMatRIP {ι n₁ n₂ : Type*} [Fintype ι] [Fintype n₁] [Fintype n₂]
    (A : ι → Matrix n₁ n₂ ℝ) (r : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ M : Matrix n₁ n₂ ℝ, M.rank ≤ r →
    (1 - δ) * ‖M‖ ^ 2 ≤ ‖WithLp.toLp 2 (matSensingOp A M)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (matSensingOp A M)‖ ^ 2 ≤ (1 + δ) * ‖M‖ ^ 2

theorem IsMatRIP.mono {ι n₁ n₂ : Type*} [Fintype ι] [Fintype n₁] [Fintype n₂]
    {A : ι → Matrix n₁ n₂ ℝ} {r₁ r₂ : ℕ} {δ₁ δ₂ : ℝ}
    (h : IsMatRIP A r₂ δ₁) (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) : IsMatRIP A r₁ δ₂ :=
  ⟨h.1.trans hδ, fun M hMr ↦ by
    obtain ⟨hl, hu⟩ := h.2 M (hMr.trans hr)
    exact ⟨by nlinarith [sq_nonneg ‖M‖], by nlinarith [sq_nonneg ‖M‖]⟩⟩

/-- Symmetric Rademacher sign `±1` from a Boolean coin. -/
@[expose] def bernoulliEntry (b : Bool) : ℝ :=
  if b then 1 else -1

theorem bernoulliEntry_true : bernoulliEntry true = 1 := rfl

theorem bernoulliEntry_false : bernoulliEntry false = -1 := rfl

theorem bernoulliEntry_sq (b : Bool) : bernoulliEntry b ^ 2 = 1 := by
  cases b <;> norm_num [bernoulliEntry]

/-- Unscaled `n × n` symmetric Bernoulli sensing matrix with entries in `{-1, +1}`. -/
@[expose] def bernoulliUnscaledMat {n : ℕ} (ω : (Fin n × Fin n) → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ bernoulliEntry (ω (i, j))

theorem bernoulliUnscaledMat_apply {n : ℕ} (ω : (Fin n × Fin n) → Bool) (i j : Fin n) :
    bernoulliUnscaledMat ω i j = bernoulliEntry (ω (i, j)) := rfl

/-- Scaled `± 1 / √α` symmetric Bernoulli sensing operator family `𝒜 : ℝ^{n × n} → ℝ^α`,
matching Theorem 4.1 (`thm:iso`). -/
@[expose] noncomputable def bernoulliSensingOp (α n : ℕ)
    (ω : Fin α → (Fin n × Fin n) → Bool) : Fin α → Matrix (Fin n) (Fin n) ℝ :=
  fun t ↦ (Real.sqrt (α : ℝ))⁻¹ • bernoulliUnscaledMat (ω t)

theorem bernoulliSensingOp_apply (α n : ℕ) (ω : Fin α → (Fin n × Fin n) → Bool) (t : Fin α) :
    bernoulliSensingOp α n ω t = (Real.sqrt (α : ℝ))⁻¹ • bernoulliUnscaledMat (ω t) := rfl

/-- Product probability measure on `α` independent `n × n` symmetric Bernoulli matrices. -/
@[expose] noncomputable def bernoulliMeasure (α n : ℕ) :
    Measure (Fin α → (Fin n × Fin n) → Bool) :=
  Measure.pi fun _ : Fin α ↦ rademacherProductMeasure (Fin n × Fin n)

/-- `bernoulliMeasure α n` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliMeasure (α n : ℕ) :
    IsProbabilityMeasure (bernoulliMeasure α n) := by
  unfold bernoulliMeasure
  have : ∀ _ : Fin α, IsProbabilityMeasure (rademacherProductMeasure (Fin n × Fin n)) :=
    fun _ ↦ instIsProbabilityMeasureRademacherProductMeasure (Fin n × Fin n)
  infer_instance

private instance instIsProbabilityMeasureBernoulliMeasure (α n : ℕ) :
    IsProbabilityMeasure (bernoulliMeasure α n) :=
  isProbabilityMeasure_bernoulliMeasure α n

/-- Every outcome `ω : Fin α → (Fin n × Fin n) → Bool` has exact probability
`(Fintype.card _)⁻¹` under `bernoulliMeasure α n`. -/
theorem bernoulliMeasure_singleton (α n : ℕ) (ω : Fin α → (Fin n × Fin n) → Bool) :
    bernoulliMeasure α n {ω} =
      (Fintype.card (Fin α → (Fin n × Fin n) → Bool) : ENNReal)⁻¹ := by
  have : ∀ _ : Fin α, IsProbabilityMeasure (rademacherProductMeasure (Fin n × Fin n)) :=
    fun _ ↦ instIsProbabilityMeasureRademacherProductMeasure (Fin n × Fin n)
  have hQ : ∀ u : (Fin n × Fin n) → Bool,
      rademacherProductMeasure (Fin n × Fin n) {u} = ((2 : ENNReal) ^ (n * n))⁻¹ := by
    intro u
    rw [rademacherProductMeasure_def, Measure.pi_singleton]
    have h1 : ∀ p : Fin n × Fin n,
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {u p} =
          (2 : ENNReal)⁻¹ := by
      intro p
      have hcoe1 : ((unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ : ℝ≥0) : ENNReal) =
          (2 : ENNReal)⁻¹ := by
        have : (unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ : ℝ≥0) =
            (2 : ℝ≥0)⁻¹ := by
          ext; change (1 / 2 : ℝ) = 2⁻¹; norm_num
        rw [this, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
      have hcoe2 : ((unitInterval.toNNReal
          (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) : ℝ≥0) : ENNReal) =
          (2 : ENNReal)⁻¹ := by
        have : (unitInterval.toNNReal
            (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by
          ext; change (1 - (1 / 2 : ℝ)) = 2⁻¹; norm_num
        rw [this, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
      cases u p
      · simpa [ProbabilityTheory.bernoulliMeasure] using hcoe2
      · simpa [ProbabilityTheory.bernoulliMeasure] using hcoe1
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ENNReal.inv_pow]
  rw [bernoulliMeasure, Measure.pi_singleton]
  simp_rw [hQ]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow, ← pow_mul]
  have hcard : Fintype.card (Fin α → (Fin n × Fin n) → Bool) = 2 ^ (n * n * α) := by
    simp [Fintype.card_prod, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hcard]; push_cast; exact ENNReal.inv_pow.symm

/-- Exact bridge between `bernoulliMeasure α n` and `ProbComp.uniform` for any event `P`. -/
theorem bernoulliMeasure_real_eq_uniform_succProbability (α n : ℕ)
    (P : (Fin α → (Fin n × Fin n) → Bool) → Prop) [DecidablePred P] :
    (bernoulliMeasure α n).real {ω | P ω} =
      (Game.succProbability (ProbComp.eval do
        let ω ← ProbComp.uniform (Fin α → (Fin n × Fin n) → Bool)
        return decide (P ω)) : ℝ) := by
  classical
  have : IsProbabilityMeasure (bernoulliMeasure α n) :=
    instIsProbabilityMeasureBernoulliMeasure α n
  have hLHS : bernoulliMeasure α n {ω | P ω} =
      (Finset.univ.filter P).card *
        (Fintype.card (Fin α → (Fin n × Fin n) → Bool) : ENNReal)⁻¹ := by
    have hset : ({ω | P ω} : Set _) = ⋃ ω ∈ Finset.univ.filter P, {ω} := by ext ω; simp
    rw [hset, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [bernoulliMeasure_singleton, Finset.sum_const, nsmul_eq_mul]
  have hRHS : (ProbComp.eval do
        let ω ← ProbComp.uniform (Fin α → (Fin n × Fin n) → Bool)
        return decide (P ω)) true =
      (Finset.univ.filter P).card *
        (Fintype.card (Fin α → (Fin n × Fin n) → Bool) : ENNReal)⁻¹ := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_apply,
      PMF.pure_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : P ω <;> simp [h]
  rw [Measure.real, Game.succProbability]
  change (bernoulliMeasure α n {ω | P ω}).toReal =
    ((ProbComp.eval do
      let ω ← ProbComp.uniform (Fin α → (Fin n × Fin n) → Bool)
      return decide (P ω)) true).toNNReal
  rw [hLHS, hRHS]; rfl

private theorem frobenius_inner_bernoulliUnscaledMat {n : ℕ}
    (b : (Fin n × Fin n) → Bool) (M : Matrix (Fin n) (Fin n) ℝ) :
    ⟪bernoulliUnscaledMat b, M⟫_ℝ =
      ⟪WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2),
        rademacherEuclideanVec (Fin n × Fin n) b⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bernoulliUnscaledMat, bernoulliEntry, Matrix.of_apply, star_trivial,
    rademacherEuclideanVec_apply, mul_comm]

private theorem norm_toLp_matrix_eq_frobenius {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (fun p : Fin m × Fin n ↦ M p.1 p.2)‖ = ‖M‖ := by
  have hsq : ‖WithLp.toLp 2 (fun p : Fin m × Fin n ↦ M p.1 p.2)‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin m × Fin n ↦ M p.1 p.2)), norm_nonneg M]

/-- Frobenius norm squared equals the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [← norm_toLp_matrix_eq_frobenius, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private theorem frobenius_norm_mul_le_spectralOpNorm_mul {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    ‖A * B‖ ≤ spectralOpNorm A * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (spectralOpNorm A * ‖B‖) ^ 2 := by
    conv_lhs => rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
    conv_rhs => rw [mul_pow, frobenius_norm_sq_eq_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let bj : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun l ↦ B l j
    have hcol : ∑ i : Fin m, (A * B) i j ^ 2 = ‖Matrix.toEuclideanLin A bj‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [bj, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Real.norm_eq_abs, sq_abs]
    have hbj : ∑ l : Fin k, B l j ^ 2 = ‖bj‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [bj, Real.norm_eq_abs, sq_abs]
    rw [hcol, hbj, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralOpNorm_mul A bj) 2
  nlinarith [norm_nonneg (A * B),
    mul_nonneg (spectralOpNorm_nonneg A) (norm_nonneg B)]

private theorem frobenius_norm_mul_le_mul_spectralOpNorm {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * spectralOpNorm B := by
  have hT : ‖(A * B)ᵀ‖ = ‖A * B‖ := by
    rw [← schattenNorm_two_eq_frobenius_norm, ← schattenNorm_two_eq_frobenius_norm,
      schattenNorm_transpose]
  have hAT : ‖Aᵀ‖ = ‖A‖ := by
    rw [← schattenNorm_two_eq_frobenius_norm, ← schattenNorm_two_eq_frobenius_norm,
      schattenNorm_transpose]
  rw [← hT, Matrix.transpose_mul, ← hAT, ← spectralOpNorm_transpose B, mul_comm]
  exact frobenius_norm_mul_le_spectralOpNorm_mul Bᵀ Aᵀ

private theorem bernoulliUnscaledMat_isotropic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ b, ⟪bernoulliUnscaledMat b, M⟫_ℝ ^ 2 ∂(rademacherProductMeasure (Fin n × Fin n)) =
      ‖M‖ ^ 2 := by
  let Q := rademacherProductMeasure (Fin n × Fin n)
  have : IsProbabilityMeasure Q := instIsProbabilityMeasureRademacherProductMeasure _
  have hsubG := isSubgaussianVec_rademacherEuclideanVec (Fin n × Fin n)
  have hpair : ∀ p q : Fin n × Fin n,
      ∫ b, bernoulliEntry (b p) * bernoulliEntry (b q) ∂Q = if p = q then 1 else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have h1 : ∀ b : (Fin n × Fin n) → Bool, bernoulliEntry (b p) * bernoulliEntry (b p) = 1 :=
        fun b ↦ by cases b p <;> simp [bernoulliEntry]
      simp_rw [h1]; simp [Q]
    · simp only [hpq, ↓reduceIte]
      have hφ : Measurable bernoulliEntry := Measurable.of_discrete
      have hindep_all : iIndepFun (fun (j : Fin n × Fin n) (b : (Fin n × Fin n) → Bool) ↦
          bernoulliEntry (b j)) Q := by
        rw [show Q = rademacherProductMeasure (Fin n × Fin n) from rfl,
          rademacherProductMeasure_def]
        exact iIndepFun_pi fun _ ↦ hφ.aemeasurable
      have hint_mul := (hindep_all.indepFun hpq).integral_fun_mul_eq_mul_integral
        (hφ.comp (measurable_pi_apply p)).aestronglyMeasurable
        (hφ.comp (measurable_pi_apply q)).aestronglyMeasurable
      have hmean : ∫ b, bernoulliEntry (b p) ∂Q = 0 := by
        simpa [bernoulliEntry, rademacherEuclideanVec_apply] using
          (hsubG.hasSubgaussianMGF_coord_euclideanSpace p).integral_eq_zero
      simpa [hmean] using hint_mul
  have hexpand : ∀ b : (Fin n × Fin n) → Bool,
      ⟪bernoulliUnscaledMat b, M⟫_ℝ ^ 2 =
        ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          (M p.1 p.2 * M q.1 q.2) * (bernoulliEntry (b p) * bernoulliEntry (b q)) := by
    intro b
    have hsum : ⟪bernoulliUnscaledMat b, M⟫_ℝ =
        ∑ p : Fin n × Fin n, M p.1 p.2 * bernoulliEntry (b p) := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [bernoulliUnscaledMat, mul_comm]
    rw [hsum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hinner : ∀ p : Fin n × Fin n,
      (∫ b, ∑ q : Fin n × Fin n,
          (M p.1 p.2 * M q.1 q.2) * (bernoulliEntry (b p) * bernoulliEntry (b q)) ∂Q) =
        M p.1 p.2 ^ 2 := by
    intro p
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    simp only [integral_const_mul, hpair p, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sq]
  trans ∑ p : Fin n × Fin n, M p.1 p.2 ^ 2
  · exact Finset.sum_congr rfl fun p _ ↦ hinner p
  · rw [← norm_toLp_matrix_eq_frobenius M, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change M p.1 p.2 ^ 2 = ‖M p.1 p.2‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]

private theorem exists_rank_net {n q : ℕ} (hqn : q ≤ n) :
    ∃ N : Finset (Matrix (Fin n) (Fin n) ℝ),
      (∀ X' ∈ N, X'.rank ≤ q ∧ ‖X'‖ ≤ 1) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℝ, X.rank ≤ q → ‖X‖ = 1 →
        ∃ X' ∈ N, ‖X - X'‖ ≤ (1 / 100 : ℝ)) ∧
      (N.card : ℝ) ≤ (601 : ℝ) ^ (q * (2 * n + 1)) := by
  classical
  let η : ℝ≥0 := ⟨1 / 300, by norm_num⟩
  have hη : η ≠ 0 := by
    intro h
    have h1 : (η : ℝ) = 0 := congrArg NNReal.toReal h
    have h2 : (η : ℝ) = 1 / 300 := rfl
    linarith
  have h601 : (1 + 2 / (η : ℝ)) = 601 := by
    change (1 : ℝ) + 2 / (1 / 300 : ℝ) = 601; norm_num
  obtain ⟨N_U, hNU_le, hNU_cov, hNU_card⟩ := exists_l2Op_net n q η hη
  obtain ⟨N_S, hNS_sub, hNS_cov, hNS_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := EuclideanSpace ℝ (Fin q)) (A := Metric.closedBall 0 1) (x := 0) (r := 1)
      hη Set.Subset.rfl
  have hfinq : Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) = q := by simp
  let mkMat : Matrix (Fin n) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin q) ℝ →
      Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ t.1 * Matrix.diagonal (fun j ↦ t.2.1 j) * t.2.2ᵀ
  let N : Finset (Matrix (Fin n) (Fin n) ℝ) := (N_U ×ˢ (N_S ×ˢ N_U)).image mkMat
  refine ⟨N, ?_, ?_, ?_⟩
  · intro X' hX'
    rcases Finset.mem_image.mp hX' with ⟨⟨U', σ', V'⟩, hmem, rfl⟩
    obtain ⟨hU', h2⟩ := Finset.mem_product.mp hmem
    obtain ⟨hσ', hV'⟩ := Finset.mem_product.mp h2
    have hU1 : spectralOpNorm U' ≤ 1 := hNU_le U' hU'
    have hV1 : spectralOpNorm V' ≤ 1 := hNU_le V' hV'
    have hσ1 : ‖σ'‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hNS_sub hσ'
    have hdiag_norm : ‖Matrix.diagonal (fun j : Fin q ↦ σ' j)‖ = ‖σ'‖ := by
      have hsq : ‖Matrix.diagonal (fun j : Fin q ↦ σ' j)‖ ^ 2 = ‖σ'‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp [Real.norm_eq_abs, sq_abs]
        · intro k _ hkj; simp [hkj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      nlinarith [norm_nonneg (Matrix.diagonal (fun j : Fin q ↦ σ' j)), norm_nonneg σ']
    constructor
    · have h1 : (U' * Matrix.diagonal (fun j ↦ σ' j) * V'ᵀ).rank ≤
          (U' * Matrix.diagonal (fun j ↦ σ' j)).rank := Matrix.rank_mul_le_left _ _
      have h2 : (U' * Matrix.diagonal (fun j ↦ σ' j)).rank ≤ U'.rank := Matrix.rank_mul_le_left _ _
      have h3 : U'.rank ≤ q := by
        rw [Matrix.rank]
        simpa using LinearMap.finrank_range_le U'.mulVecLin
      exact h1.trans (h2.trans h3)
    · calc ‖U' * Matrix.diagonal (fun j ↦ σ' j) * V'ᵀ‖
          ≤ ‖U' * Matrix.diagonal (fun j ↦ σ' j)‖ * spectralOpNorm V'ᵀ :=
            frobenius_norm_mul_le_mul_spectralOpNorm _ _
        _ ≤ (spectralOpNorm U' * ‖Matrix.diagonal (fun j ↦ σ' j)‖) * spectralOpNorm V' := by
            rw [spectralOpNorm_transpose]
            exact mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_spectralOpNorm_mul _ _)
              (spectralOpNorm_nonneg V')
        _ ≤ (1 * 1) * 1 := by
            rw [hdiag_norm]
            exact mul_le_mul (mul_le_mul hU1 hσ1 (norm_nonneg _) zero_le_one) hV1
              (spectralOpNorm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  · intro X hXrank hXnorm
    obtain ⟨U, V, hSVD⟩ := exists_svd_factorization X
    let Uq : Matrix (Fin n) (Fin q) ℝ :=
      Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
    let Vq : Matrix (Fin n) (Fin q) ℝ :=
      Matrix.of fun i j ↦ (V : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
    let σq : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun j ↦ singVal X ⟨j.val, by omega⟩
    have hX_fac : X = Uq * Matrix.diagonal (fun j ↦ σq j) * Vqᵀ := by
      conv_lhs => rw [hSVD]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_apply, Matrix.diagonal_apply, Uq, Vq, σq, Matrix.of_apply,
        RCLike.ofReal_real_eq_id, id_eq]
      have hinner_lhs : ∀ k : Fin n,
          (∑ l : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i l *
              rectDiag n n (fun t ↦ singVal X t) l k) =
            (U : Matrix (Fin n) (Fin n) ℝ) i k * singVal X ⟨k.val, by omega⟩ := fun k ↦ by
        rw [Finset.sum_eq_single k]
        · simp [rectDiag_apply]
        · intro l _ hlk
          rw [rectDiag_apply_of_ne (h := fun h ↦ hlk (Fin.ext h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [hinner_lhs]
      have hinner_rhs : ∀ k : Fin q,
          (∑ l : Fin q, (U : Matrix (Fin n) (Fin n) ℝ) i ⟨l.val, lt_of_lt_of_le l.isLt hqn⟩ *
              (if l = k then singVal X ⟨l.val, by omega⟩ else 0)) =
            (U : Matrix (Fin n) (Fin n) ℝ) i ⟨k.val, lt_of_lt_of_le k.isLt hqn⟩ *
              singVal X ⟨k.val, by omega⟩ := fun k ↦ by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [hinner_rhs]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val < q)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.val < q),
          (U : Matrix (Fin n) (Fin n) ℝ) i k * singVal X ⟨k.val, by omega⟩ *
            (V : Matrix (Fin n) (Fin n) ℝ) j k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hge : q ≤ k.val := by have := (Finset.mem_filter.mp hk).2; omega
          have hsv0 : singVal X ⟨k.val, by omega⟩ = 0 :=
            (singVal_eq_zero_iff_rank_le X _).mpr (hXrank.trans hge)
          simp [hsv0]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin q → ℕ) h))
        (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hqn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have htrunc_op : ∀ (Q : Matrix.unitaryGroup (Fin n) ℝ),
        spectralOpNorm (Matrix.of fun (i : Fin n) (j : Fin q) ↦
          (Q : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩) ≤ 1 := by
      intro Q
      rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      let x_pad : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun j ↦ if hj : j.val < q then x ⟨j.val, hj⟩ else 0
      have happ : Matrix.toEuclideanLin
            (Matrix.of fun (i : Fin n) (j : Fin q) ↦
              (Q : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩) x =
          Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x_pad := by
        ext i
        change (∑ j : Fin q,
            (Q : Matrix (Fin n) (Fin n) ℝ) i ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩ * x j) =
          ∑ j : Fin n, (Q : Matrix (Fin n) (Fin n) ℝ) i j * x_pad j
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < q)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < q),
            (Q : Matrix (Fin n) (Fin n) ℝ) i j * x_pad j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hge : ¬ j.val < q := (Finset.mem_filter.mp hj).2
            simp [x_pad, hge]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin q → ℕ) h))
          (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hqn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) fun j hj ↦ ?_
        have hlt : j.val < q := (Finset.mem_filter.mp hj).2
        simp [x_pad, hlt]
      have hx_pad_norm : ‖x_pad‖ = ‖x‖ := by
        have hsq : ‖x_pad‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < q)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < q), ‖x_pad j‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hge : ¬ j.val < q := (Finset.mem_filter.mp hj).2
              simp [x_pad, hge]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin q → ℕ) h))
            (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hqn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) fun j hj ↦ ?_
          have hlt : j.val < q := (Finset.mem_filter.mp hj).2
          simp [x_pad, hlt]
        nlinarith [norm_nonneg x_pad, norm_nonneg x]
      have hQ_norm : ‖Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x_pad‖ = ‖x_pad‖ := by
        have hsq : ‖Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x_pad‖ ^ 2 =
            ‖x_pad‖ ^ 2 := by
          have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.property
          have hmul : Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ
              (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x_pad) = x_pad := by
            ext i
            have : ((Q : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ
                ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x_pad.ofLp)) i = x_pad.ofLp i := by
              rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
            exact this
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x_pad),
          norm_nonneg x_pad]
      change ‖Matrix.toEuclideanLin _ x‖ ≤ ‖x‖
      rw [happ, hQ_norm, hx_pad_norm]
    have hσq_norm : ‖σq‖ ≤ 1 := by
      have hsq : ‖σq‖ ^ 2 ≤ 1 := by
        have hXsq : ‖X‖ ^ 2 = 1 := by rw [hXnorm]; norm_num
        rw [EuclideanSpace.norm_sq_eq, ← hXsq, ← sum_sq_singVal_eq_frobenius_norm_sq X]
        have hle := Finset.sum_le_univ_sum_of_nonneg
          (s := Finset.univ.filter fun k : Fin (min n n) ↦ k.val < q)
          (f := fun k ↦ singVal X k ^ 2) (fun _ ↦ sq_nonneg _)
        refine le_trans ?_ hle
        refine le_of_eq (Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min n n) → ℕ) h))
          (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          fun j _ ↦ by simp [σq, Real.norm_eq_abs, sq_abs])
      nlinarith [norm_nonneg σq]
    obtain ⟨U', hU', hdU⟩ := hNU_cov Uq (htrunc_op U)
    obtain ⟨V', hV', hdV⟩ := hNU_cov Vq (htrunc_op V)
    obtain ⟨σ', hσ', hdσ⟩ := hNS_cov.exists_norm_sub_le
      (show σq ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 by
        simpa [Metric.mem_closedBall, dist_zero_right] using hσq_norm)
    have hU'1 : spectralOpNorm U' ≤ 1 := hNU_le U' hU'
    have hσ'1 : ‖σ'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hNS_sub hσ'
    refine ⟨mkMat (U', σ', V'), Finset.mem_image.mpr ⟨(U', σ', V'),
      Finset.mem_product.mpr ⟨hU', Finset.mem_product.mpr ⟨hσ', hV'⟩⟩, rfl⟩, ?_⟩
    have hdiag_norm : ∀ v : EuclideanSpace ℝ (Fin q),
        ‖Matrix.diagonal (fun j ↦ v j)‖ = ‖v‖ := fun v ↦ by
      have hsq : ‖Matrix.diagonal (fun j ↦ v j)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp [Real.norm_eq_abs, sq_abs]
        · intro k _ hkj; simp [hkj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      nlinarith [norm_nonneg (Matrix.diagonal (fun j ↦ v j)), norm_nonneg v]
    have htel : X - mkMat (U', σ', V') =
        Uq * Matrix.diagonal (fun j ↦ (σq - σ') j) * Vqᵀ +
        (Uq - U') * Matrix.diagonal (fun j ↦ σ' j) * Vqᵀ +
        U' * Matrix.diagonal (fun j ↦ σ' j) * (Vq - V')ᵀ := by
      dsimp only [mkMat]
      rw [hX_fac]
      have hsub_d : Matrix.diagonal (fun j ↦ (σq - σ') j) =
          Matrix.diagonal (fun j ↦ σq j) - Matrix.diagonal (fun j ↦ σ' j) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsub_d, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.sub_mul, Matrix.mul_sub]
      abel
    have h1 : ‖Uq * Matrix.diagonal (fun j ↦ (σq - σ') j) * Vqᵀ‖ ≤ (η : ℝ) := by
      calc _ ≤ ‖Uq * Matrix.diagonal (fun j ↦ (σq - σ') j)‖ * spectralOpNorm Vqᵀ :=
            frobenius_norm_mul_le_mul_spectralOpNorm _ _
        _ ≤ (spectralOpNorm Uq * ‖Matrix.diagonal (fun j ↦ (σq - σ') j)‖) * spectralOpNorm Vq := by
            rw [spectralOpNorm_transpose]
            exact mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_spectralOpNorm_mul _ _)
              (spectralOpNorm_nonneg _)
        _ ≤ (1 * (η : ℝ)) * 1 := by
            rw [hdiag_norm]
            exact mul_le_mul (mul_le_mul (htrunc_op U) hdσ (norm_nonneg _) zero_le_one)
              (htrunc_op V) (spectralOpNorm_nonneg _) (by positivity)
        _ = (η : ℝ) := by ring
    have h2 : ‖(Uq - U') * Matrix.diagonal (fun j ↦ σ' j) * Vqᵀ‖ ≤ (η : ℝ) := by
      calc _ ≤ ‖(Uq - U') * Matrix.diagonal (fun j ↦ σ' j)‖ * spectralOpNorm Vqᵀ :=
            frobenius_norm_mul_le_mul_spectralOpNorm _ _
        _ ≤ (spectralOpNorm (Uq - U') * ‖Matrix.diagonal (fun j ↦ σ' j)‖) * spectralOpNorm Vq := by
            rw [spectralOpNorm_transpose]
            exact mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_spectralOpNorm_mul _ _)
              (spectralOpNorm_nonneg _)
        _ ≤ ((η : ℝ) * 1) * 1 := by
            rw [hdiag_norm]
            exact mul_le_mul (mul_le_mul hdU hσ'1 (norm_nonneg _) (by positivity))
              (htrunc_op V) (spectralOpNorm_nonneg _) (by positivity)
        _ = (η : ℝ) := by ring
    have h3 : ‖U' * Matrix.diagonal (fun j ↦ σ' j) * (Vq - V')ᵀ‖ ≤ (η : ℝ) := by
      calc _ ≤ ‖U' * Matrix.diagonal (fun j ↦ σ' j)‖ * spectralOpNorm (Vq - V')ᵀ :=
            frobenius_norm_mul_le_mul_spectralOpNorm _ _
        _ ≤ (spectralOpNorm U' * ‖Matrix.diagonal (fun j ↦ σ' j)‖) * spectralOpNorm (Vq - V') := by
            rw [spectralOpNorm_transpose]
            exact mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_spectralOpNorm_mul _ _)
              (spectralOpNorm_nonneg _)
        _ ≤ (1 * 1) * (η : ℝ) := by
            rw [hdiag_norm]
            exact mul_le_mul (mul_le_mul hU'1 hσ'1 (norm_nonneg _) zero_le_one)
              hdV (spectralOpNorm_nonneg _) (by norm_num)
        _ = (η : ℝ) := by ring
    rw [htel]
    have hsum : ‖Uq * Matrix.diagonal (fun j ↦ (σq - σ') j) * Vqᵀ +
          (Uq - U') * Matrix.diagonal (fun j ↦ σ' j) * Vqᵀ +
          U' * Matrix.diagonal (fun j ↦ σ' j) * (Vq - V')ᵀ‖ ≤
        ‖Uq * Matrix.diagonal (fun j ↦ (σq - σ') j) * Vqᵀ‖ +
          ‖(Uq - U') * Matrix.diagonal (fun j ↦ σ' j) * Vqᵀ‖ +
          ‖U' * Matrix.diagonal (fun j ↦ σ' j) * (Vq - V')ᵀ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h3η : 3 * (η : ℝ) = 1 / 100 := by change 3 * (1 / 300 : ℝ) = 1 / 100; norm_num
    linarith
  · have hcard : N.card ≤ N_U.card * (N_S.card * N_U.card) := by
      calc N.card ≤ (N_U ×ˢ (N_S ×ˢ N_U)).card := Finset.card_image_le
        _ = N_U.card * (N_S.card * N_U.card) := by simp [Finset.card_product]
    have hcard_r : (N.card : ℝ) ≤ (N_U.card : ℝ) * ((N_S.card : ℝ) * (N_U.card : ℝ)) := by
      exact_mod_cast hcard
    rw [h601] at hNU_card
    have hS' : (N_S.card : ℝ) ≤ (601 : ℝ) ^ q := by
      simpa [hfinq, mul_one, h601] using hNS_card
    calc (N.card : ℝ) ≤ (N_U.card : ℝ) * ((N_S.card : ℝ) * (N_U.card : ℝ)) := hcard_r
      _ ≤ (601 : ℝ) ^ (n * q) * ((601 : ℝ) ^ q * (601 : ℝ) ^ (n * q)) := by gcongr
      _ = (601 : ℝ) ^ (n * q + (q + n * q)) := by rw [← pow_add, ← pow_add]
      _ = (601 : ℝ) ^ (q * (2 * n + 1)) := by congr 1; ring

private theorem lintegral_ofReal_exp_quarter_sq_gaussianReal :
    ∫⁻ g, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal 2 := by
  have hpdf : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hpdf, lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
    (by fun_prop)]
  have hfn : ∀ g : ℝ,
      (gaussianPDF 0 1 * fun x ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * x ^ 2))) g =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * g ^ 2)) := by
    intro g
    simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 g)]
    congr 1
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, mul_assoc]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hfn]
  have hint : Integrable (fun g : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * g ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 4 : ℝ)) = Real.sqrt 2 := by
    have h1 : Real.pi / (1 / 4 : ℝ) = (2 * Real.pi) * 2 := by ring
    rw [h1, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  rw [hval]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem mgf_sq_sub_integral_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {c : ℝ≥0}
    (hZm : Measurable Z) (hc : 0 < (c : ℝ)) (hZ : HasSubgaussianMGF Z c μ)
    {θ : ℝ} (hθ : (c : ℝ) * |θ| ≤ 1 / 8) :
    Integrable (fun ω ↦ Real.exp (θ * (Z ω ^ 2 - ∫ ω', Z ω' ^ 2 ∂μ))) μ ∧
      mgf (fun ω ↦ Z ω ^ 2 - ∫ ω', Z ω' ^ 2 ∂μ) μ θ ≤
        Real.exp (384 * (c : ℝ) ^ 2 * θ ^ 2) := by
  let B : ℝ := 4 * (c : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  let γ : Measure ℝ := gaussianReal 0 1
  let F : Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (Real.sqrt (2 / B) * Z p.1 * p.2))
  have hF_meas : Measurable F := by fun_prop
  have hsq : Real.sqrt (2 / B) ^ 2 = 2 / B := Real.sq_sqrt (by positivity)
  have hleft : ∀ ω : Ω, ∫⁻ g, F (ω, g) ∂γ = ENNReal.ofReal (Real.exp (Z ω ^ 2 / B)) := fun ω ↦ by
    let u : ℝ := Real.sqrt (2 / B) * Z ω
    have hmgf_u : ∫⁻ g, F (ω, g) ∂γ = ENNReal.ofReal (mgf (fun g ↦ g) γ u) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal u)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    rw [hmgf_u, mgf_fun_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, u]
    congr 2
    rw [mul_pow, hsq]; ring
  have hright : ∀ g : ℝ, ∫⁻ ω, F (ω, g) ∂μ ≤ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) :=
    fun g ↦ by
      let t : ℝ := Real.sqrt (2 / B) * g
      have hslice : (fun ω ↦ F (ω, g)) = fun ω ↦ ENNReal.ofReal (Real.exp (t * Z ω)) :=
        funext fun _ ↦ by dsimp [F, t]; ring_nf
      rw [hslice, ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable_exp_mul t)
          (.of_forall fun _ ↦ (Real.exp_pos _).le), ← mgf]
      refine ENNReal.ofReal_le_ofReal ((hZ.mgf_le t).trans_eq ?_)
      congr 1; dsimp [t, B]; rw [mul_pow, hsq]; field_simp [hc.ne']; ring
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω ^ 2 / B)) ∂μ ≤ ENNReal.ofReal 2 :=
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω ^ 2 / B)) ∂μ
        = ∫⁻ g, ∫⁻ ω, F (ω, g) ∂μ ∂γ := by
            simp_rw [← hleft]
            exact (lintegral_prod F hF_meas.aemeasurable).symm.trans
              (lintegral_prod_symm' F hF_meas)
      _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) ∂γ := lintegral_mono hright
      _ ≤ ENNReal.ofReal 2 := lintegral_ofReal_exp_quarter_sq_gaussianReal
  have hexp_int : Integrable (fun ω ↦ Real.exp (Z ω ^ 2 / B)) μ := by
    refine ⟨(by fun_prop : Measurable fun ω ↦ Real.exp (Z ω ^ 2 / B)).aestronglyMeasurable, ?_⟩
    have henorm : (fun ω ↦ ‖Real.exp (Z ω ^ 2 / B)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (Z ω ^ 2 / B)) :=
      funext fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le
    rw [hasFiniteIntegral_def, henorm]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hexp_le : ∫ ω, Real.exp (Z ω ^ 2 / B) ∂μ ≤ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2),
      ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlint
  obtain ⟨hint, hmgf⟩ := TauCeti.mgf_sub_integral_le_of_nonneg_exp_le_two (θ := θ)
    (hZm.pow_const 2).aemeasurable (.of_forall fun _ ↦ sq_nonneg _) hB hexp_int hexp_le
    (by dsimp [B]; linarith)
  exact ⟨hint, hmgf.trans_eq (by dsimp [B]; ring_nf)⟩

private theorem measureReal_abs_sum_sq_sub_integral_gt_le_of_subgaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hc : 0 < (c : ℝ)) (hXm : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)|} ≤
      2 * Real.exp (-(1 / 1536) * min (t ^ 2 / ((c : ℝ) ^ 2 * Fintype.card ι)) (t / c)) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P
  have hY : iIndepFun Y P :=
    hindep.comp (fun i x ↦ x ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) (fun _ ↦ by fun_prop)
  have hYm : ∀ i, AEMeasurable (Y i) P := fun i ↦ ((hXm i).pow_const 2).sub_const _ |>.aemeasurable
  have hconst : min (1 / (4 * (384 : ℝ))) (1 / (2 * (8 : ℝ))) = 1 / 1536 := by norm_num
  simpa only [hconst] using
    TauCeti.measureReal_abs_gt_le_two_mul_exp_min_of_mgf_le
      (Y := fun ω ↦ ∑ i, Y i ω)
      (C₁ := 384) (C₂ := 8) (F := (c : ℝ) ^ 2 * Fintype.card ι) (op := (c : ℝ))
      (by norm_num) (by norm_num) (by positivity) c.coe_nonneg
      (fun θ hθ ↦ by
        have hθ' : (c : ℝ) * |θ| ≤ 1 / 8 := by linarith
        refine ⟨hY.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
            (fun i _ ↦ hYm i)
            (fun i _ ↦ (mgf_sq_sub_integral_le_of_hasSubgaussianMGF (hXm i) hc (hX i) hθ').1), ?_⟩
        have hsum := hY.mgf_sum_le_exp_sum (s := Finset.univ) (fun i _ ↦ hYm i)
          (fun i _ ↦ (mgf_sq_sub_integral_le_of_hasSubgaussianMGF (hXm i) hc (hX i) hθ').2)
        refine hsum.trans_eq ?_
        congr 1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring) ht

private theorem rank_smul_le_of_matrix {n : ℕ} (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (c • Z).rank ≤ Z.rank := by
  rw [Matrix.rank, Matrix.rank]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨c • v, by simp⟩

private theorem isMatRIP_of_net_close {α n q : ℕ} (A : Fin α → Matrix (Fin n) (Fin n) ℝ)
    (hnorm_sum_A : ∑ t : Fin α, ‖A t‖ ^ 2 = (n : ℝ) ^ 2)
    (N : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hN_mem : ∀ X' ∈ N, X'.rank ≤ q ∧ ‖X'‖ ≤ 1)
    (hN_cov : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.rank ≤ q → ‖X‖ = 1 →
      ∃ X' ∈ N, ‖X - X'‖ ≤ (1 / 100 : ℝ))
    (hnot : ∀ X' ∈ N, |‖WithLp.toLp 2 (matSensingOp A X')‖ ^ 2 - ‖X'‖ ^ 2| ≤
      (1 / 100 : ℝ) * ‖X'‖ ^ 2) :
    IsMatRIP A q (1 / 11) := by
  let S_q : Set (Matrix (Fin n) (Fin n) ℝ) := {X | X.rank ≤ q ∧ ‖X‖ = 1}
  have hop_bdd : ∀ Z : Matrix (Fin n) (Fin n) ℝ,
      ‖WithLp.toLp 2 (matSensingOp A Z)‖ ≤ (n : ℝ) * ‖Z‖ := by
    intro Z
    have hsq : ‖WithLp.toLp 2 (matSensingOp A Z)‖ ^ 2 ≤ ((n : ℝ) * ‖Z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hnorm_sum_A, Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      simp only [matSensingOp_apply, Real.norm_eq_abs, sq_abs]
      have hcs := abs_real_inner_le_norm (A t) Z
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    nlinarith [norm_nonneg (WithLp.toLp 2 (matSensingOp A Z)),
      mul_nonneg (Nat.cast_nonneg n) (norm_nonneg Z)]
  let vals : Set ℝ := {v | ∃ X ∈ S_q, v = |‖WithLp.toLp 2 (matSensingOp A X)‖ - 1|}
  have hvals_bdd : BddAbove vals := ⟨(n : ℝ) + 1, by
    rintro _ ⟨X, ⟨_, hXn⟩, rfl⟩
    have h1 := hop_bdd X
    rw [hXn, mul_one] at h1
    rw [abs_le]
    constructor <;> linarith [norm_nonneg (WithLp.toLp 2 (matSensingOp A X))]⟩
  let K : ℝ := sSup vals
  have hK_ge : ∀ X ∈ S_q, |‖WithLp.toLp 2 (matSensingOp A X)‖ - 1| ≤ K := fun X hX ↦
    le_csSup hvals_bdd ⟨X, hX, rfl⟩
  have hK_nn : 0 ≤ K := by
    by_cases hne : vals.Nonempty
    · obtain ⟨v, ⟨X, _, rfl⟩⟩ := hne
      exact (abs_nonneg _).trans (le_csSup hvals_bdd ⟨X, ‹_›, rfl⟩)
    · dsimp only [K]; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hZ_op : ∀ Z : Matrix (Fin n) (Fin n) ℝ, Z.rank ≤ q →
      ‖WithLp.toLp 2 (matSensingOp A Z)‖ ≤ (1 + K) * ‖Z‖ := by
    intro Z hZr
    by_cases hZ0 : ‖Z‖ = 0
    · have hZz : Z = 0 := norm_eq_zero.mp hZ0
      subst hZz; simp [matSensingOp_zero]
    · have hZn : 0 < ‖Z‖ := lt_of_le_of_ne (norm_nonneg Z) (Ne.symm hZ0)
      let U : Matrix (Fin n) (Fin n) ℝ := (‖Z‖⁻¹) • Z
      have hUr : U.rank ≤ q := (rank_smul_le_of_matrix _ Z).trans hZr
      have hUn : ‖U‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZn), inv_mul_cancel₀ hZ0]
      have hKU := (abs_le.mp (hK_ge U ⟨hUr, hUn⟩)).2
      have hscale : ‖WithLp.toLp 2 (matSensingOp A Z)‖ =
          ‖Z‖ * ‖WithLp.toLp 2 (matSensingOp A U)‖ := by
        have heq : WithLp.toLp 2 (matSensingOp A Z) =
            ‖Z‖ • WithLp.toLp 2 (matSensingOp A U) := by
          ext t
          simp only [U, matSensingOp_smul, PiLp.smul_apply, Pi.smul_apply,
            smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hZ0, one_mul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hZn]
      rw [hscale]; nlinarith
  have hK_le : K ≤ 31 / 1000 := by
    by_cases hne : vals.Nonempty
    · have hstep : K ≤ 15 / 1000 + (1 + K) * (15 / 1000) := by
        refine csSup_le hne ?_
        rintro _ ⟨X, ⟨hXr, hXn⟩, rfl⟩
        obtain ⟨X', hX'N, hdiff⟩ := hN_cov X hXr hXn
        obtain ⟨hX'r, hX'n⟩ := hN_mem X' hX'N
        have hnet_X' := hnot X' hX'N
        let D := X - X'
        have hDr : D.rank ≤ 2 * q := by
          rw [show D = X + (-X') from sub_eq_add_neg X X']
          have hadd : (X + (-X')).rank ≤ X.rank + (-X').rank := by
            rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
            exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
              (Submodule.finrank_add_le_finrank_add_finrank _ _)
          have hneg : (-X').rank = X'.rank := by
            have hr : LinearMap.range (-X').mulVecLin = LinearMap.range X'.mulVecLin := by
              ext v
              simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
              exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, hx]⟩,
                fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, neg_neg, hx]⟩⟩
            rw [Matrix.rank, Matrix.rank, hr]
          rw [hneg] at hadd; omega
        obtain ⟨UD, VD, hSVD_D⟩ := exists_svd_factorization D
        let D₁ : Matrix (Fin n) (Fin n) ℝ :=
          (UD : Matrix _ _ ℝ) *
            rectDiag n n (fun k ↦ if k.val < q then singVal D k else 0) * (VD : Matrix _ _ ℝ)ᴴ
        let D₂ : Matrix (Fin n) (Fin n) ℝ :=
          (UD : Matrix _ _ ℝ) *
            rectDiag n n (fun k ↦ if k.val < q then 0 else singVal D k) * (VD : Matrix _ _ ℝ)ᴴ
        have hD_sum : D = D₁ + D₂ := by
          conv_lhs => rw [hSVD_D]
          rw [← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j
          simp only [Matrix.add_apply, rectDiag_apply, RCLike.ofReal_real_eq_id, id_eq]
          split_ifs <;> ring
        have hV_star : (VD : Matrix (Fin n) (Fin n) ℝ)ᴴ =
            ((star VD : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
          ((Unitary.coe_star (U := VD)).trans (Matrix.star_eq_conjTranspose _)).symm
        have hD_rank : D₁.rank ≤ q ∧ D₂.rank ≤ q := by
          have hru : ∀ (f : Fin (min n n) → ℝ) (S : Finset (Fin (min n n))),
              (∀ k ∉ S, f k = 0) →
              ((UD : Matrix _ _ ℝ) * rectDiag n n f * (VD : Matrix _ _ ℝ)ᴴ).rank ≤ S.card := by
            intro f S hS
            rw [hV_star, rank_eq_card_pos_singVal, singVal_unitary_mul_mul_unitary,
              ← rank_eq_card_pos_singVal]
            have hsub : LinearMap.range (rectDiag n n f).mulVecLin ≤
                Submodule.span ℝ (Set.image
                  (fun k : Fin (min n n) ↦
                    Pi.single (⟨k.val, by omega⟩ : Fin n) (1 : ℝ))
                  (S : Set _)) := by
              rintro _ ⟨x, rfl⟩
              have hexp : (rectDiag n n f).mulVecLin x =
                  ∑ k ∈ S, (f k * x ⟨k.val, by omega⟩) •
                    Pi.single (⟨k.val, by omega⟩ : Fin n) (1 : ℝ) := by
                ext i
                rw [Finset.sum_apply]
                change (∑ j : Fin n, rectDiag n n f i j * x j) = _
                rw [Finset.sum_eq_single i]
                · simp only [rectDiag_apply, ↓reduceDIte]
                  by_cases hi : (⟨i.val, by omega⟩ : Fin (min n n)) ∈ S
                  · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
                    · simp
                    · intro k _ hki
                      have hne : (⟨k.val, by omega⟩ : Fin n) ≠ i := fun h ↦
                        hki (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
                      simp [hne.symm]
                    · intro hnot; exact absurd hi hnot
                  · rw [hS _ hi, zero_mul]
                    symm
                    exact Finset.sum_eq_zero fun k hk ↦ by
                      have hne : (⟨k.val, by omega⟩ : Fin n) ≠ i := fun h ↦ by
                        have hk_eq : k = ⟨i.val, by omega⟩ :=
                          Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
                        exact hi (hk_eq ▸ hk)
                      simp [hne.symm]
                · intro j _ hji
                  rw [rectDiag_apply_of_ne (h := fun h ↦ hji (Fin.ext h.symm)), zero_mul]
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [hexp]
              exact Submodule.sum_mem _ fun k hk ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
            rw [Matrix.rank]
            exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by
              rw [Set.toFinset_image, Finset.toFinset_coe]; exact Finset.card_image_le))
          constructor
          · let S₁ := Finset.univ.filter fun k : Fin (min n n) ↦ k.val < q
            have hS₁ : S₁.card ≤ q := by
              have hsub : S₁.image Fin.val ⊆ Finset.range q := by
                intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
              rw [← Finset.card_image_of_injective _ Fin.val_injective]
              exact (Finset.card_le_card hsub).trans_eq (Finset.card_range q)
            exact (hru _ S₁ fun k hk ↦ by
              have hge : ¬ k.val < q := by simpa [S₁] using hk
              simp [hge]).trans hS₁
          · let S₂ := Finset.univ.filter fun k : Fin (min n n) ↦ q ≤ k.val ∧ k.val < 2 * q
            have hS₂ : S₂.card ≤ q := by
              have hsub : S₂.image (fun k : Fin (min n n) ↦ k.val - q) ⊆ Finset.range q := by
                intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
                exact Finset.mem_range.mpr (by omega)
              have hinj : Set.InjOn (fun k : Fin (min n n) ↦ k.val - q) (S₂ : Set _) := by
                intro a ha b hb h
                dsimp only at h
                have ha1 := (Finset.mem_filter.mp ha).2.1
                have hb1 := (Finset.mem_filter.mp hb).2.1
                exact Fin.ext (by omega)
              rw [← Finset.card_image_of_injOn hinj]
              exact (Finset.card_le_card hsub).trans_eq (Finset.card_range q)
            exact (hru _ S₂ fun k hk ↦ by
              by_cases hlt : k.val < q
              · simp [hlt]
              · have hge : 2 * q ≤ k.val := by
                  by_contra hlt2
                  exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
                simp [hlt, (singVal_eq_zero_iff_rank_le D k).mpr (hDr.trans hge)]).trans hS₂
        have hD_frob : ‖D₁‖ ^ 2 + ‖D₂‖ ^ 2 = ‖D‖ ^ 2 := by
          have hfrob_u : ∀ f : Fin (min n n) → ℝ,
              ‖(UD : Matrix _ _ ℝ) * rectDiag n n f * (VD : Matrix _ _ ℝ)ᴴ‖ ^ 2 =
                ∑ k : Fin (min n n), f k ^ 2 := fun f ↦ by
            rw [hV_star, ← schattenNorm_two_eq_frobenius_norm,
              schattenNorm_unitary_mul_mul_unitary, schattenNorm_two_eq_frobenius_norm,
              frobenius_norm_sq_eq_sum]
            trans ∑ i : Fin n, f ⟨i.val, by omega⟩ ^ 2
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp [rectDiag_apply]
              · intro j _ hji
                rw [rectDiag_apply_of_ne (h := fun h ↦ hji (Fin.ext h.symm)),
                  zero_pow (by norm_num)]
              · intro h; exact absurd (Finset.mem_univ i) h
            · exact Fintype.sum_equiv (finCongr (Nat.min_self n).symm) _ _ fun _ ↦ rfl
          rw [hfrob_u, hfrob_u, ← sum_sq_singVal_eq_frobenius_norm_sq D, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
        have hD_sum_norm : ‖D₁‖ + ‖D₂‖ ≤ 15 / 1000 := by
          have hsq : (‖D₁‖ + ‖D₂‖) ^ 2 ≤ (15 / 1000 : ℝ) ^ 2 := by
            have h1 : (‖D₁‖ + ‖D₂‖) ^ 2 ≤ 2 * (‖D₁‖ ^ 2 + ‖D₂‖ ^ 2) := by
              nlinarith [sq_nonneg (‖D₁‖ - ‖D₂‖)]
            have h2 : ‖D‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg D) hdiff 2
            nlinarith
          nlinarith [norm_nonneg D₁, norm_nonneg D₂]
        have hAD : ‖WithLp.toLp 2 (matSensingOp A D)‖ ≤ (1 + K) * (15 / 1000) := by
          have heq : WithLp.toLp 2 (matSensingOp A D) =
              WithLp.toLp 2 (matSensingOp A D₁) + WithLp.toLp 2 (matSensingOp A D₂) := by
            ext t; rw [hD_sum, matSensingOp_add]; rfl
          rw [heq]
          calc ‖WithLp.toLp 2 (matSensingOp A D₁) + WithLp.toLp 2 (matSensingOp A D₂)‖
              ≤ ‖WithLp.toLp 2 (matSensingOp A D₁)‖ + ‖WithLp.toLp 2 (matSensingOp A D₂)‖ :=
                norm_add_le _ _
            _ ≤ (1 + K) * ‖D₁‖ + (1 + K) * ‖D₂‖ :=
                add_le_add (hZ_op D₁ hD_rank.1) (hZ_op D₂ hD_rank.2)
            _ = (1 + K) * (‖D₁‖ + ‖D₂‖) := by ring
            _ ≤ (1 + K) * (15 / 1000) := mul_le_mul_of_nonneg_left hD_sum_norm (by linarith)
        have hX'_low : (99 / 100 : ℝ) ≤ ‖X'‖ := by
          have htri : ‖X‖ ≤ ‖X'‖ + ‖X - X'‖ := by
            simpa only [add_sub_cancel] using norm_add_le X' (X - X')
          linarith
        have hAX'_close : |‖WithLp.toLp 2 (matSensingOp A X')‖ - 1| ≤ 15 / 1000 := by
          set u : ℝ := ‖WithLp.toLp 2 (matSensingOp A X')‖
          set v : ℝ := ‖X'‖
          have hu : 0 ≤ u := norm_nonneg _
          have hv : 0 ≤ v := norm_nonneg _
          obtain ⟨hlo, hhi⟩ := abs_le.mp hnet_X'
          have hv_u : v ^ 2 ≤ 1 := by nlinarith
          have hv_l : (99 / 100 : ℝ) ^ 2 ≤ v ^ 2 := by nlinarith
          have hsq_u : u ^ 2 ≤ (1015 / 1000 : ℝ) ^ 2 := by linarith
          have hsq_l : (985 / 1000 : ℝ) ^ 2 ≤ u ^ 2 := by linarith
          rw [abs_le]
          exact ⟨by nlinarith, by nlinarith⟩
        have hrev : |‖WithLp.toLp 2 (matSensingOp A X)‖ -
            ‖WithLp.toLp 2 (matSensingOp A X')‖| ≤ ‖WithLp.toLp 2 (matSensingOp A D)‖ := by
          have heq : WithLp.toLp 2 (matSensingOp A D) =
              WithLp.toLp 2 (matSensingOp A X) - WithLp.toLp 2 (matSensingOp A X') := by
            ext t; simp [D, matSensingOp_sub]
          rw [heq]
          exact abs_norm_sub_norm_le _ _
        have htri_abs : |‖WithLp.toLp 2 (matSensingOp A X)‖ - 1| ≤
            |‖WithLp.toLp 2 (matSensingOp A X)‖ - ‖WithLp.toLp 2 (matSensingOp A X')‖| +
              |‖WithLp.toLp 2 (matSensingOp A X')‖ - 1| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (‖WithLp.toLp 2 (matSensingOp A X)‖ -
              ‖WithLp.toLp 2 (matSensingOp A X')‖)
              (‖WithLp.toLp 2 (matSensingOp A X')‖ - 1)
        linarith
      linarith
    · dsimp only [K]; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num
  refine ⟨by norm_num, fun X hXr ↦ ?_⟩
  by_cases hX0 : ‖X‖ = 0
  · have hXz : X = 0 := norm_eq_zero.mp hX0
    subst hXz; simp [matSensingOp_zero]
  · have hXn : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
    let U : Matrix (Fin n) (Fin n) ℝ := (‖X‖⁻¹) • X
    have hUr : U.rank ≤ q := (rank_smul_le_of_matrix _ X).trans hXr
    have hUn : ‖U‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hXn), inv_mul_cancel₀ hX0]
    have hU_close := abs_le.mp ((hK_ge U ⟨hUr, hUn⟩).trans hK_le)
    have hU_sq : (1 - (1 / 11 : ℝ)) ≤ ‖WithLp.toLp 2 (matSensingOp A U)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (matSensingOp A U)‖ ^ 2 ≤ (1 + (1 / 11 : ℝ)) := by
      constructor <;> nlinarith
    have hscale : ‖WithLp.toLp 2 (matSensingOp A X)‖ ^ 2 =
        ‖X‖ ^ 2 * ‖WithLp.toLp 2 (matSensingOp A U)‖ ^ 2 := by
      have heq : WithLp.toLp 2 (matSensingOp A X) =
          ‖X‖ • WithLp.toLp 2 (matSensingOp A U) := by
        ext t
        simp only [U, matSensingOp_smul, PiLp.smul_apply, Pi.smul_apply,
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hX0, one_mul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hXn, mul_pow]
    rw [hscale]
    constructor <;> nlinarith [sq_nonneg ‖X‖]

/-- Explicit constant `250000000` for symmetric Bernoulli rank-RIP with distortion `δ = 1 / 11`. -/
@[expose] def bernoulliRIPConst : ℕ := 250000000

theorem bernoulliRIPConst_pos : 0 < bernoulliRIPConst := by
  decide

/-- **Symmetric Bernoulli Matrix RIP (failure-probability bound)**: for `1 ≤ q ≤ n`, `0 < ζ`, and
`α ≥ 250000000 * max (q * (2 * n + 1)) (log ζ⁻¹)`, the scaled symmetric Bernoulli sensing family
`bernoulliSensingOp α n ω` fails `IsMatRIP _ q (1 / 11)` with probability at most `ζ`. -/
theorem bernoulliMatrix_isMatRIP_compl_le {α n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ζ : ℝ} (hζ0 : 0 < ζ)
    (hα : (bernoulliRIPConst : ℝ) * max ((q : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹) ≤ (α : ℝ)) :
    (bernoulliMeasure α n).real
        {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)}ᶜ ≤ ζ := by
  have : IsProbabilityMeasure (bernoulliMeasure α n) :=
    instIsProbabilityMeasureBernoulliMeasure α n
  let Q := rademacherProductMeasure (Fin n × Fin n)
  have : IsProbabilityMeasure Q := instIsProbabilityMeasureRademacherProductMeasure _
  have hn1 : 1 ≤ n := le_trans hq1 hqn
  have hM_ge3 : (3 : ℝ) ≤ max ((q : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹) := by
    refine le_trans ?_ (le_max_left _ _)
    have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hα_pos : (0 : ℝ) < (α : ℝ) := by
    have hc : (0 : ℝ) < (bernoulliRIPConst : ℝ) := by norm_num [bernoulliRIPConst]
    nlinarith
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ := exists_rank_net hqn
  -- Single-matrix Bernstein tail via `TauCeti.Probability.Moments.SubGaussian.SquaredSum`.
  have hsingle : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (bernoulliMeasure α n).real
        {ω | (1 / 100 : ℝ) * ‖M‖ ^ 2 <
          |‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) M)‖ ^ 2 - ‖M‖ ^ 2|} ≤
        2 * Real.exp (-(1 / 15360000 : ℝ) * (α : ℝ)) := by
    intro M
    by_cases hM0 : ‖M‖ = 0
    · have hMz : M = 0 := norm_eq_zero.mp hM0
      subst hMz
      have hempty : {ω : Fin α → (Fin n × Fin n) → Bool |
          (1 / 100 : ℝ) * ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 <
            |‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) 0)‖ ^ 2 -
              ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2|} = ∅ := by
        ext ω; simp [matSensingOp_zero]
      rw [hempty, measureReal_empty]
      positivity
    · have hMn_pos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg M) (Ne.symm hM0)
      let X : Fin α → (Fin α → (Fin n × Fin n) → Bool) → ℝ :=
        fun t ω ↦ ⟪bernoulliUnscaledMat (ω t), M⟫_ℝ
      have hindep : iIndepFun X (bernoulliMeasure α n) :=
        iIndepFun_pi fun _ ↦
          (Measurable.of_discrete : Measurable fun b ↦ ⟪bernoulliUnscaledMat b, M⟫_ℝ).aemeasurable
      have hmp : ∀ t : Fin α, MeasurePreserving (Function.eval t) (bernoulliMeasure α n) Q :=
        fun t ↦ measurePreserving_eval (fun _ : Fin α ↦ Q) t
      have hsubG : ∀ t : Fin α, HasSubgaussianMGF (X t) (‖M‖₊ ^ 2) (bernoulliMeasure α n) := by
        intro t
        let vM : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun p ↦ M p.1 p.2
        have hbase := isSubgaussianVec_rademacherEuclideanVec (Fin n × Fin n) vM
        have hvM_norm : ‖vM‖₊ = ‖M‖₊ := by
          ext; exact norm_toLp_matrix_eq_frobenius M
        refine ⟨fun s ↦ Integrable.of_finite, fun s ↦ ?_⟩
        let g : ((Fin n × Fin n) → Bool) → ℝ :=
          fun b ↦ Real.exp (s * ⟪vM, rademacherEuclideanVec (Fin n × Fin n) b⟫_ℝ)
        have hg : Measurable g := Measurable.of_discrete
        have heq : mgf (X t) (bernoulliMeasure α n) s =
            mgf (fun b ↦ ⟪vM, rademacherEuclideanVec (Fin n × Fin n) b⟫_ℝ) Q s := by
          have hpt : (fun ω ↦ Real.exp (s * X t ω)) = fun ω ↦ g (ω t) := by
            ext ω; simp only [X, g, frobenius_inner_bernoulliUnscaledMat, vM]
          rw [mgf, mgf, hpt, ← (hmp t).map_eq]
          exact (integral_map (measurable_pi_apply t).aemeasurable hg.aestronglyMeasurable).symm
        rw [heq, ← hvM_norm]
        simpa [one_mul] using hbase.mgf_le s
      have hiso : ∀ t : Fin α, ∫ ω, X t ω ^ 2 ∂(bernoulliMeasure α n) = ‖M‖ ^ 2 := by
        intro t
        let g : ((Fin n × Fin n) → Bool) → ℝ := fun b ↦ ⟪bernoulliUnscaledMat b, M⟫_ℝ ^ 2
        have hg : Measurable g := Measurable.of_discrete
        change ∫ ω, g (ω t) ∂(bernoulliMeasure α n) = ‖M‖ ^ 2
        have hint : ∫ ω, g (ω t) ∂(bernoulliMeasure α n) = ∫ b, g b ∂Q := by
          rw [← (hmp t).map_eq]
          exact (integral_map (measurable_pi_apply t).aemeasurable hg.aestronglyMeasurable).symm
        rw [hint]
        exact bernoulliUnscaledMat_isotropic M
      have htail := measureReal_abs_sum_sq_sub_integral_gt_le_of_subgaussian
        (by rw [NNReal.coe_pow, coe_nnNorm]; positivity)
        (fun _ ↦ Measurable.of_discrete) hindep hsubG
        (t := (1 / 100 : ℝ) * (α : ℝ) * ‖M‖ ^ 2) (by positivity)
      have hset_eq :
          {ω : Fin α → (Fin n × Fin n) → Bool |
            (1 / 100 : ℝ) * ‖M‖ ^ 2 <
              |‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) M)‖ ^ 2 - ‖M‖ ^ 2|} =
          {ω | (1 / 100 : ℝ) * (α : ℝ) * ‖M‖ ^ 2 <
            |∑ t : Fin α, (X t ω ^ 2 - ∫ ω', X t ω' ^ 2 ∂(bernoulliMeasure α n))|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hiso]
        have hnorm_op : ‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) M)‖ ^ 2 =
            (α : ℝ)⁻¹ * ∑ t : Fin α, X t ω ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [matSensingOp_apply, bernoulliSensingOp, X,
            Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial, Real.norm_eq_abs,
            sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg α)]
        rw [hnorm_op, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hfac : |∑ t : Fin α, X t ω ^ 2 - (α : ℝ) * ‖M‖ ^ 2| =
            (α : ℝ) * |(α : ℝ)⁻¹ * ∑ t : Fin α, X t ω ^ 2 - ‖M‖ ^ 2| := by
          calc |∑ t : Fin α, X t ω ^ 2 - (α : ℝ) * ‖M‖ ^ 2|
              = |(α : ℝ) * ((α : ℝ)⁻¹ * ∑ t : Fin α, X t ω ^ 2 - ‖M‖ ^ 2)| := by
                  congr 1; rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
            _ = (α : ℝ) * |(α : ℝ)⁻¹ * ∑ t : Fin α, X t ω ^ 2 - ‖M‖ ^ 2| := by
                  rw [abs_mul, abs_of_pos hα_pos]
        rw [hfac]
        constructor <;> intro h <;> nlinarith
      rw [hset_eq]
      refine htail.trans_eq ?_
      congr 2
      have hc_coe : ((‖M‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖M‖ ^ 2 := by
        rw [NNReal.coe_pow, coe_nnNorm]
      have hmin : min (((1 / 100 : ℝ) * (α : ℝ) * ‖M‖ ^ 2) ^ 2 /
            (((‖M‖₊ ^ 2 : ℝ≥0) : ℝ) ^ 2 * (Fintype.card (Fin α) : ℝ)))
            (((1 / 100 : ℝ) * (α : ℝ) * ‖M‖ ^ 2) / ((‖M‖₊ ^ 2 : ℝ≥0) : ℝ)) =
          (1 / 10000 : ℝ) * (α : ℝ) := by
        rw [hc_coe, Fintype.card_fin]
        have h1 : ((1 / 100 : ℝ) * (α : ℝ) * ‖M‖ ^ 2) ^ 2 / ((‖M‖ ^ 2) ^ 2 * (α : ℝ)) =
            (1 / 10000 : ℝ) * (α : ℝ) := by field_simp [hM0, hα_pos.ne']; ring
        have h2 : (1 / 100 : ℝ) * (α : ℝ) * ‖M‖ ^ 2 / ‖M‖ ^ 2 = (1 / 100 : ℝ) * (α : ℝ) := by
          field_simp [hM0]
        rw [h1, h2]
        exact min_eq_left (by linarith)
      rw [hmin]; ring
  -- Deterministic net-to-all upgrade: if `N` passes tolerance `1/100`, `IsMatRIP _ q (1/11)` holds.
  have hnet_sub :
      {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)}ᶜ ⊆
        ⋃ M ∈ N, {ω | (1 / 100 : ℝ) * ‖M‖ ^ 2 <
          |‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) M)‖ ^ 2 - ‖M‖ ^ 2|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    apply hω
    have hnorm_sum_A : ∑ t : Fin α, ‖bernoulliSensingOp α n ω t‖ ^ 2 = (n : ℝ) ^ 2 := by
      have hterm : ∀ t : Fin α, ‖bernoulliSensingOp α n ω t‖ ^ 2 = (α : ℝ)⁻¹ * (n : ℝ) ^ 2 :=
        fun t ↦ by
          rw [bernoulliSensingOp, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg α), frobenius_norm_sq_eq_sum]
          congr 1
          have h1 : ∀ i j : Fin n, bernoulliUnscaledMat (ω t) i j ^ 2 = 1 := fun i j ↦ by
            simp only [bernoulliUnscaledMat, Matrix.of_apply, bernoulliEntry]
            cases ω t (i, j) <;> norm_num
          simp_rw [h1]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hα_pos.ne', one_mul]
    exact isMatRIP_of_net_close (bernoulliSensingOp α n ω) hnorm_sum_A N hN_mem hN_cov hnot
  -- Union bound over `M ∈ N`.
  have hunion :
      (bernoulliMeasure α n).real
        {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)}ᶜ ≤
        (N.card : ℝ) * (2 * Real.exp (-(1 / 15360000 : ℝ) * (α : ℝ))) := by
    calc (bernoulliMeasure α n).real {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)}ᶜ
        ≤ (bernoulliMeasure α n).real (⋃ M ∈ N, {ω | (1 / 100 : ℝ) * ‖M‖ ^ 2 <
            |‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) M)‖ ^ 2 - ‖M‖ ^ 2|}) :=
          measureReal_mono hnet_sub (measure_ne_top _ _)
      _ ≤ ∑ M ∈ N, (bernoulliMeasure α n).real {ω | (1 / 100 : ℝ) * ‖M‖ ^ 2 <
            |‖WithLp.toLp 2 (matSensingOp (bernoulliSensingOp α n ω) M)‖ ^ 2 - ‖M‖ ^ 2|} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _M ∈ N, (2 * Real.exp (-(1 / 15360000 : ℝ) * (α : ℝ))) :=
          Finset.sum_le_sum fun M _ ↦ hsingle M
      _ = (N.card : ℝ) * (2 * Real.exp (-(1 / 15360000 : ℝ) * (α : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h601_exp : (601 : ℝ) ≤ Real.exp 7 := by
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (27 / 10 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hN_exp : (N.card : ℝ) ≤ Real.exp (7 * ((q : ℝ) * (2 * n + 1))) := by
    calc (N.card : ℝ) ≤ (601 : ℝ) ^ (q * (2 * n + 1)) := hN_card
      _ ≤ (Real.exp 7) ^ (q * (2 * n + 1)) := pow_le_pow_left₀ (by norm_num) h601_exp _
      _ = Real.exp (7 * ((q : ℝ) * (2 * n + 1))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_arg : 1 + 7 * ((q : ℝ) * (2 * n + 1)) + -(1 / 15360000 : ℝ) * (α : ℝ) ≤
      Real.log ζ := by
    let M : ℝ := max ((q : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹)
    have hM1 : (q : ℝ) * (2 * n + 1) ≤ M := le_max_left _ _
    have hM2 : Real.log ζ⁻¹ ≤ M := le_max_right _ _
    have hM3 : (3 : ℝ) ≤ M := hM_ge3
    have hαM : (250000000 : ℝ) * M ≤ (α : ℝ) := by
      change ((bernoulliRIPConst : ℕ) : ℝ) * M ≤ (α : ℝ); exact hα
    rw [Real.log_inv] at hM2
    linarith
  calc (bernoulliMeasure α n).real {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)}ᶜ
      ≤ (N.card : ℝ) * (2 * Real.exp (-(1 / 15360000 : ℝ) * (α : ℝ))) := hunion
    _ ≤ Real.exp (7 * ((q : ℝ) * (2 * n + 1))) *
          (Real.exp 1 * Real.exp (-(1 / 15360000 : ℝ) * (α : ℝ))) := by gcongr
    _ = Real.exp (1 + 7 * ((q : ℝ) * (2 * n + 1)) + -(1 / 15360000 : ℝ) * (α : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log ζ) := Real.exp_le_exp.mpr hexp_arg
    _ = ζ := Real.exp_log hζ0

/-- **Symmetric Bernoulli Matrix RIP (high-probability event form)**: under the hypotheses of
`bernoulliMatrix_isMatRIP_compl_le`, `IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)` holds
with probability at least `1 - ζ`. -/
theorem bernoulliMatrix_isMatRIP {α n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ζ : ℝ} (hζ0 : 0 < ζ)
    (hα : (bernoulliRIPConst : ℝ) * max ((q : ℝ) * (2 * n + 1)) (Real.log ζ⁻¹) ≤ (α : ℝ)) :
    1 - ζ ≤ (bernoulliMeasure α n).real
        {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)} := by
  have : IsProbabilityMeasure (bernoulliMeasure α n) :=
    instIsProbabilityMeasureBernoulliMeasure α n
  have hcompl := bernoulliMatrix_isMatRIP_compl_le hq1 hqn hζ0 hα
  have hmeas : MeasurableSet {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)} :=
    MeasurableSet.of_discrete
  have hprob : (bernoulliMeasure α n).real
        {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)} =
      1 - (bernoulliMeasure α n).real
        {ω | IsMatRIP (bernoulliSensingOp α n ω) q (1 / 11)}ᶜ := by
    rw [probReal_compl_eq_one_sub hmeas]; ring
  linarith

end BernoulliRIP

end

end Papers.arxiv_2307_03529
