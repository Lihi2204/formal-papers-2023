module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Cheng Jiang, Hui-Ming Wang, "Two-phase
   Unsourced Random Access in Massive MIMO: Performance Analysis and Approximate Message Passing
   Decoder", arXiv:2306.15193 (v1), https://arxiv.org/abs/2306.15193. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15193/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2306_15193.SystemModel
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Replicated Channel Expectation and Overlap Gram Matrices

Formalizes the Bayesian posterior partition function, finite-system free entropy, overlap Gram
matrices, and exact integer-$n$ replicated Gaussian channel expectation from Section IV.A and
Appendix A of Jiang and Wang (`arXiv:2306.15193v1`).

## Main declarations

- `Papers.arxiv_2306_15193.allOnesMatrix`, `Papers.arxiv_2306_15193.oneHotCodeword`,
  `Papers.arxiv_2306_15193.oneHotRowConfig`,
  `Papers.arxiv_2306_15193.secondMoment_oneHotCodeword`: all-ones matrix $\boldsymbol{\amalg}_N$,
  real one-hot codewords, row configurations, and second-moment identity $N^{-1}\mathbf{I}_N$.
- `Papers.arxiv_2306_15193.partitionFunction`, `Papers.arxiv_2306_15193.finiteFreeEntropy`,
  `Papers.arxiv_2306_15193.overlapGram`, `Papers.arxiv_2306_15193.overlapGram_transpose`,
  `Papers.arxiv_2306_15193.overlapGram_self_posSemidef`: posterior partition function
  $\mathcal{Z}(\mathbf{Y}, \mathbf{S})$, finite free entropy $\mathcal{F}_K$, and overlap
  matrices $\mathbf{C}, \mathbf{Q}^{(a)}, \mathbf{M}^{(a)}, \mathbf{T}^{(ab)}$.
- `Papers.arxiv_2306_15193.replicatedGaussianChannelFactor_eq`,
  `Papers.arxiv_2306_15193.replicatedPartition_expectation_eq`: exact Gaussian quadratic
  expectation $\mathcal{X}_m = \mathrm{Re}(\det(\mathbf{I}_{Nn} + \sigma^{-2}\mathbf{G})^{-1})$
  and factorization of $\mathbb{E}[\mathcal{Z}^n]$ across $M$ independent antenna rows.

## Source correspondence

From `a.tex` (`arXiv:2306.15193v1`):
- `\label{part}` (Eq. 9) and Eq. 10: `partitionFunction`, `partitionFunction_pos`,
  `finiteFreeEntropy`.
- `\label{ove}` (Eq. 31): `overlapGram`, `overlapGram_transpose`, `overlapGram_self_posSemidef`.
- `\label{Xm}` (Eq. 32) and `\label{EZn}` (Eq. 30): `replicatedGaussianChannelFactor_eq`,
  `replicatedPartition_expectation_eq`.

## Formalization Notes

- Appendix A (`a.tex:796`): expanding $(\mathbf{x}_k - \hat{\mathbf{x}}_k^{(a)})^T
  (\mathbf{x}_k - \hat{\mathbf{x}}_k^{(b)})$ yields off-diagonal cross terms
  $-\mathbf{M}^{(b)} - \mathbf{M}^{(a)T}$ rather than $-\mathbf{M}^{(a)} - \mathbf{M}^{(b)T}$;
  both coincide under replica symmetry $\mathbf{M}^{(a)} = \mathbf{M}$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexOrder Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2306_15193

section AllOnesAndCodewords

/-- The $N \times N$ all-ones matrix $\boldsymbol{\amalg}_N$ over a type with `1`. -/
def allOnesMatrix (N : ℕ) (R : Type*) [One R] : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (N : ℕ) (R : Type*) [One R] :
    allOnesMatrix N R = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entry evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (N : ℕ) (R : Type*) [One R] (i j : Fin N) :
    allOnesMatrix N R i j = 1 := by rfl

/-- The transpose of `allOnesMatrix` is itself. -/
@[simp]
theorem allOnesMatrix_transpose (N : ℕ) (R : Type*) [One R] :
    (allOnesMatrix N R)ᵀ = allOnesMatrix N R := by rfl

/-- Squaring the $N \times N$ all-ones matrix scales it by $N$:
$\boldsymbol{\amalg}_N^2 = N \boldsymbol{\amalg}_N$. -/
theorem allOnesMatrix_mul_allOnesMatrix (N : ℕ) (R : Type*) [NonAssocSemiring R] :
    allOnesMatrix N R * allOnesMatrix N R = (N : R) • allOnesMatrix N R := by
  ext i j; simp [Matrix.mul_apply]

/-- Over $\mathbb{R}$, the all-ones matrix $\boldsymbol{\amalg}_N$ is positive semidefinite. -/
theorem allOnesMatrix_posSemidef (N : ℕ) : (allOnesMatrix N ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      allOnesMatrix_transpose]) fun x ↦ ?_
  have h : star x ⬝ᵥ allOnesMatrix N ℝ *ᵥ x = (∑ i : Fin N, x i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, allOnesMatrix_apply, one_mul,
      ← Finset.sum_mul, ← sq]
  rw [h]; exact sq_nonneg _

/-- The $i$-th standard one-hot codeword $\mathbf{e}_i \in \{0, 1\}^N$ with unit transmit power. -/
def oneHotCodeword (N : ℕ) (i : Fin N) : Fin N → ℝ :=
  fun j ↦ if j = i then 1 else 0

/-- Definitional unfolding of `oneHotCodeword`. -/
theorem oneHotCodeword_def (N : ℕ) (i : Fin N) :
    oneHotCodeword N i = fun j ↦ if j = i then 1 else 0 := by rfl

/-- Entry evaluation of `oneHotCodeword`. -/
@[simp, grind =]
theorem oneHotCodeword_apply (N : ℕ) (i j : Fin N) :
    oneHotCodeword N i j = if j = i then 1 else 0 := by rfl

/-- Real row-one-hot configuration matrix $\mathbf{X} \in \{0, 1\}^{K \times N}$ associated with
user codeword indices $w : \mathrm{Fin}\,K \to \mathrm{Fin}\,N$. -/
def oneHotRowConfig (K N : ℕ) (w : Fin K → Fin N) : Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k j ↦ oneHotCodeword N (w k) j

/-- Definitional unfolding of `oneHotRowConfig`. -/
theorem oneHotRowConfig_def (K N : ℕ) (w : Fin K → Fin N) :
    oneHotRowConfig K N w = Matrix.of fun k j ↦ oneHotCodeword N (w k) j := by rfl

/-- Entry evaluation of `oneHotRowConfig`. -/
@[simp, grind =]
theorem oneHotRowConfig_apply (K N : ℕ) (w : Fin K → Fin N) (k : Fin K) (j : Fin N) :
    oneHotRowConfig K N w k j = oneHotCodeword N (w k) j := by rfl

/-- Embedding `oneHotRowConfig` into $\mathbb{C}$ recovers `oneHotMatrix` at unit amplitudes. -/
theorem map_ofReal_oneHotRowConfig (K N : ℕ) (w : Fin K → Fin N) :
    (oneHotRowConfig K N w).map Complex.ofReal = oneHotMatrix K N w (fun _ ↦ 1) := by
  ext k j
  simp only [Matrix.map_apply, oneHotRowConfig_apply, oneHotCodeword_apply, oneHotMatrix_apply]
  split_ifs <;> simp

/-- Summing rank-one outer products $\mathbf{e}_i \mathbf{e}_i^T$ over all $i \in \mathrm{Fin}\,N$
yields the identity matrix $\mathbf{I}_N$. -/
theorem sum_vecMulVec_oneHotCodeword (N : ℕ) :
    (∑ i : Fin N, vecMulVec (oneHotCodeword N i) (oneHotCodeword N i)) =
      (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext j k
  simp only [Matrix.sum_apply, vecMulVec_apply, oneHotCodeword_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

/-- Second-order moment of the uniform one-hot codeword prior:
$\mathbf{C} = \frac{1}{N}\sum_{i=1}^N \mathbf{e}_i \mathbf{e}_i^T = \frac{1}{N}\mathbf{I}_N$. -/
theorem secondMoment_oneHotCodeword (N : ℕ) :
    (N : ℝ)⁻¹ • ∑ i : Fin N, vecMulVec (oneHotCodeword N i) (oneHotCodeword N i) =
      (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [sum_vecMulVec_oneHotCodeword]

end AllOnesAndCodewords

section PartitionAndOverlaps

/-- Posterior partition function
$\mathcal{Z}(\mathbf{Y}, \mathbf{S}) = \sum_{\hat{\mathbf{X}}} p(\hat{\mathbf{X}})
\exp(-\sigma^{-2}\|\mathbf{Y} - \mathbf{S}\hat{\mathbf{X}}\|_F^2)$ under the uniform
one-hot prior $p(\hat{\mathbf{X}}) = N^{-K}$. -/
def partitionFunction (M K N : ℕ) (σSq : ℝ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  ((N : ℝ)⁻¹) ^ K *
    ∑ w : Fin K → Fin N,
      Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
        Complex.normSq ((Y - S * oneHotMatrix K N w (fun _ ↦ 1)) m j))

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def (M K N : ℕ) (σSq : ℝ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin K) ℂ) :
    partitionFunction M K N σSq Y S =
      ((N : ℝ)⁻¹) ^ K *
        ∑ w : Fin K → Fin N,
          Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
            Complex.normSq ((Y - S * oneHotMatrix K N w (fun _ ↦ 1)) m j)) := by rfl

/-- Positivity of the partition function whenever $N > 0$. -/
theorem partitionFunction_pos (M K N : ℕ) (hN : 0 < N) (σSq : ℝ)
    (Y : Matrix (Fin M) (Fin N) ℂ) (S : Matrix (Fin M) (Fin K) ℂ) :
    0 < partitionFunction M K N σSq Y S := by
  rw [partitionFunction_def]
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩)

/-- Finite-system free entropy
$\mathcal{F}_K(\mathbf{Y}, \mathbf{S}) = K^{-1}\log \mathcal{Z}(\mathbf{Y}, \mathbf{S})$. -/
def finiteFreeEntropy (M K N : ℕ) (σSq : ℝ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  (K : ℝ)⁻¹ * Real.log (partitionFunction M K N σSq Y S)

/-- Definitional unfolding of `finiteFreeEntropy`. -/
theorem finiteFreeEntropy_def (M K N : ℕ) (σSq : ℝ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (S : Matrix (Fin M) (Fin K) ℂ) :
    finiteFreeEntropy M K N σSq Y S =
      (K : ℝ)⁻¹ * Real.log (partitionFunction M K N σSq Y S) := by rfl

/-- Normalized overlap Gram matrix $K^{-1}\mathbf{A}^T\mathbf{B} = K^{-1}\sum_{k=1}^K
\mathbf{a}_k^T\mathbf{b}_k$ defining $\mathbf{C}, \mathbf{Q}^{(a)}, \mathbf{M}^{(a)},
\mathbf{T}^{(ab)}$. -/
def overlapGram {K N : ℕ} (A B : Matrix (Fin K) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (K : ℝ)⁻¹ • (Aᵀ * B)

/-- Definitional unfolding of `overlapGram`. -/
theorem overlapGram_def {K N : ℕ} (A B : Matrix (Fin K) (Fin N) ℝ) :
    overlapGram A B = (K : ℝ)⁻¹ • (Aᵀ * B) := by rfl

/-- Entry evaluation of `overlapGram`. -/
@[simp, grind =]
theorem overlapGram_apply {K N : ℕ} (A B : Matrix (Fin K) (Fin N) ℝ) (i j : Fin N) :
    overlapGram A B i j = (K : ℝ)⁻¹ * ∑ k : Fin K, A k i * B k j := by
  simp [overlapGram_def, Matrix.mul_apply]

/-- Transposing an overlap Gram matrix swaps its arguments:
$(K^{-1}\mathbf{A}^T\mathbf{B})^T = K^{-1}\mathbf{B}^T\mathbf{A}$. -/
theorem overlapGram_transpose {K N : ℕ} (A B : Matrix (Fin K) (Fin N) ℝ) :
    (overlapGram A B)ᵀ = overlapGram B A := by
  rw [overlapGram_def, overlapGram_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Every self-overlap Gram matrix $K^{-1}\mathbf{A}^T\mathbf{A}$ is positive semidefinite. -/
theorem overlapGram_self_posSemidef {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℝ) :
    (overlapGram A A).PosSemidef := by
  rw [overlapGram_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).smul (by positivity)

/-- Expression of `overlapGram` as the empirical average of row outer products
$K^{-1}\sum_{k=1}^K \mathbf{a}_k^T\mathbf{b}_k$. -/
theorem overlapGram_eq_sum_vecMulVec {K N : ℕ} (A B : Matrix (Fin K) (Fin N) ℝ) :
    overlapGram A B = (K : ℝ)⁻¹ • ∑ k : Fin K, vecMulVec (A k) (B k) := by
  ext i j
  simp only [overlapGram_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum]

end PartitionAndOverlaps

section GaussianChannelFactorAndReplication

private lemma posDef_add_posSemidef {ι : Type*} [Finite ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.add hB.isHermitian) fun x hx ↦ ?_
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx) (hB.dotProduct_mulVec_nonneg x)

private lemma continuous_sum_finset {ι X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) (f : ι → X → α)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.fun_add h2

/-- Exact Gaussian quadratic expectation for any Hermitian positive-semidefinite covariance $G$:
$\int \exp(-\sigma^{-2}\|\mathbf{v}\|^2)\,d\mathcal{N}_{\mathbb{C}}(0, \mathbf{G})(\mathbf{v}) =
\mathrm{Re}\left(\det(\mathbf{I} + \sigma^{-2}\mathbf{G})^{-1}\right)$. -/
theorem replicatedGaussianChannelFactor_eq_of_posSemidef {n N : ℕ}
    (G : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ) (hG : G.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    ∫ v, Real.exp (-σSq⁻¹ * ∑ idx, Complex.normSq (v idx)) ∂(properComplexGaussianMeasure 0 G) =
      ((1 + (σSq⁻¹ : ℂ) • G).det)⁻¹.re := by
  let ι := Fin n × Fin N
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := complexGaussianRealCovariance G
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff G).2 hG
  have hσInv : (0 : ℝ) < σSq⁻¹ := inv_pos.mpr hσ
  let P : Matrix ι ι ℂ := 1 + (σSq⁻¹ : ℂ) • G
  have hP : P.PosDef := posDef_add_posSemidef Matrix.PosDef.one
    (by rw [← Complex.ofReal_inv]; exact hG.smul (Complex.zero_le_real.mpr hσInv.le))
  have hpencil_S :
      1 - (2 * (-σSq⁻¹)) • ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * S) = P.realify := by
    rw [Matrix.one_mul]
    have hsmul : -(2 * (-σSq⁻¹)) • S = ((σSq⁻¹ : ℂ) • G).realify := by
      ext p q
      rcases p with i | i <;> rcases q with j | j <;>
        simp [S, complexGaussianRealCovariance_def] <;> ring
    rw [sub_eq_add_neg, ← neg_smul, hsmul]
    change (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) + ((σSq⁻¹ : ℂ) • G).realify =
      (1 + (σSq⁻¹ : ℂ) • G).realify
    rw [Matrix.realify_add, Matrix.realify_one]
  have ht :
      (1 - (2 * (-σSq⁻¹)) • (CFC.sqrt S * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * CFC.sqrt S)).PosDef := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg, ← Matrix.one_mul S, hpencil_S]
    exact Matrix.posDef_realify_iff.2 hP
  have hmgf := mgf_inner_toEuclideanLin_multivariateGaussian hS Matrix.isHermitian_one ht
  rw [hpencil_S] at hmgf
  have hmgf' :
      (∫ x : EuclideanSpace ℝ (ι ⊕ ι),
          Real.exp ((-σSq⁻¹) * ⟪x, (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin x⟫)
          ∂(multivariateGaussian 0 S)) = P.realify.det ^ (-1 / 2 : ℝ) := hmgf
  have hcont_f :
      Continuous (fun v : ι → ℂ ↦ Real.exp (-σSq⁻¹ * ∑ idx : ι, Complex.normSq (v idx))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_sum_finset Finset.univ _ fun idx _ ↦
        Complex.continuous_normSq.comp (continuous_apply idx)))
  have hint_eq :
      (∫ v, Real.exp (-σSq⁻¹ * ∑ idx, Complex.normSq (v idx)) ∂(properComplexGaussianMeasure 0 G)) =
        ∫ x : EuclideanSpace ℝ (ι ⊕ ι),
          Real.exp ((-σSq⁻¹) * ⟪x, (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin x⟫)
          ∂(multivariateGaussian 0 S) := by
    rw [properComplexGaussianMeasure_def, map_zero,
      integral_map (complexToRealEuclidean ι).symm.continuous.aemeasurable
        hcont_f.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1; congr 1
    have hlin : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).toEuclideanLin x = x := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hlin]
    conv_rhs => rw [← (complexToRealEuclidean ι).apply_symm_apply x, inner_complexToRealEuclidean]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
  rw [hint_eq, hmgf']
  have hdet_pos : 0 < P.det.re := (Complex.pos_iff.mp hP.det_pos).1
  have hdet_im : P.det.im = 0 := (Complex.pos_iff.mp hP.det_pos).2.symm
  have hdet_eq : P.det = (P.det.re : ℂ) := Complex.ext rfl hdet_im
  have hhalf : ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 := by norm_num
  rw [Matrix.det_realify, RCLike.normSq_to_complex, Complex.normSq_apply, hdet_im, mul_zero,
    add_zero, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le, hhalf, Real.rpow_neg_one,
    hdet_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rfl

/-- Exact Gaussian quadratic expectation (`\label{Xm}`, Eq. 35): for any Hermitian
positive-definite block covariance $\mathbf{G} \in \mathbb{C}^{(nN)\times(nN)}$ and $\sigma^2 > 0$,
$\int \exp(-\sigma^{-2}\|\mathbf{v}\|^2)\,d\mathcal{N}_{\mathbb{C}}(0, \mathbf{G})(\mathbf{v}) =
\mathrm{Re}\left(\det(\mathbf{I}_{nN} + \sigma^{-2}\mathbf{G})^{-1}\right)$. -/
theorem replicatedGaussianChannelFactor_eq {n N : ℕ}
    (G : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ) (hG : G.PosDef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    ∫ v, Real.exp (-σSq⁻¹ * ∑ idx, Complex.normSq (v idx)) ∂(properComplexGaussianMeasure 0 G) =
      ((1 + (σSq⁻¹ : ℂ) • G).det)⁻¹.re :=
  replicatedGaussianChannelFactor_eq_of_posSemidef G hG.posSemidef hσ

/-- Replicated channel-plus-noise covariance matrix $\mathbf{G} \in \mathbb{C}^{(nN)\times(nN)}$
with $(a, b)$ block $\frac{K}{M}(\mathbf{C} - \mathbf{M}^{(b)} - \mathbf{M}^{(a)T} +
\mathbf{T}^{(ab)}) + \sigma^2 \mathbf{I}_N$, where $\mathbf{T}^{(aa)} = \mathbf{Q}^{(a)}$. -/
def replicatedCovarianceBlock {N n : ℕ} (αInv σSq : ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ)
    (Q M_ov : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (T : Fin n → Fin n → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
  Matrix.of fun (a, i) (b, j) ↦
    let blk := if a = b then Q a else T a b
    ((αInv * (C i j - M_ov b i j - M_ov a j i + blk i j) +
      if i = j then σSq else 0) : ℂ)

/-- Definitional unfolding of `replicatedCovarianceBlock`. -/
theorem replicatedCovarianceBlock_def {N n : ℕ} (αInv σSq : ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ)
    (Q M_ov : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (T : Fin n → Fin n → Matrix (Fin N) (Fin N) ℝ) :
    replicatedCovarianceBlock αInv σSq C Q M_ov T =
      Matrix.of fun (a, i) (b, j) ↦
        let blk := if a = b then Q a else T a b
        ((αInv * (C i j - M_ov b i j - M_ov a j i + blk i j) +
          if i = j then σSq else 0) : ℂ) := by rfl

/-- Entry evaluation of `replicatedCovarianceBlock`. -/
@[simp, grind =]
theorem replicatedCovarianceBlock_apply {N n : ℕ} (αInv σSq : ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ)
    (Q M_ov : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (T : Fin n → Fin n → Matrix (Fin N) (Fin N) ℝ)
    (a b : Fin n) (i j : Fin N) :
    replicatedCovarianceBlock αInv σSq C Q M_ov T (a, i) (b, j) =
      ((αInv * (C i j - M_ov b i j - M_ov a j i + (if a = b then Q a else T a b) i j) +
        if i = j then σSq else 0) : ℂ) := by rfl

/-- Single-antenna row covariance of $(s_m, \boldsymbol{\xi}_m) \in \mathbb{C}^K \oplus
\mathbb{C}^N$ with i.i.d. $s_{m,k} \sim \mathcal{N}_{\mathbb{C}}(0, M^{-1})$ and
$\xi_{m,j} \sim \mathcal{N}_{\mathbb{C}}(0, \sigma^2)$. -/
def replicatedRowNoiseCov (M K N : ℕ) (σSq : ℝ) : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ : Fin K ↦ ((M : ℝ)⁻¹ : ℂ)) (fun _ : Fin N ↦ (σSq : ℂ)))

/-- Definitional unfolding of `replicatedRowNoiseCov`. -/
theorem replicatedRowNoiseCov_def (M K N : ℕ) (σSq : ℝ) :
    replicatedRowNoiseCov M K N σSq =
      Matrix.diagonal (Sum.elim (fun _ : Fin K ↦ ((M : ℝ)⁻¹ : ℂ))
        (fun _ : Fin N ↦ (σSq : ℂ))) := by rfl

/-- The row covariance matrix `replicatedRowNoiseCov` is positive semidefinite for
$\sigma^2 \ge 0$. -/
theorem replicatedRowNoiseCov_posSemidef (M K N : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (replicatedRowNoiseCov M K N σSq).PosSemidef := by
  rw [replicatedRowNoiseCov_def]
  refine Matrix.PosSemidef.diagonal ?_
  intro idx
  rcases idx with k | j
  · simp only [Pi.zero_apply, Sum.elim_inl, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg M))
  · simp only [Pi.zero_apply, Sum.elim_inr]
    exact Complex.zero_le_real.mpr hσ

/-- Canonical product probability measure over $M$ independent BS antennas for the normalized
channel $\mathbf{S} \in \mathbb{C}^{M \times K}$ and noise $\boldsymbol{\Xi} \in
\mathbb{C}^{M \times N}$. -/
def canonicalChannelNoiseMeasure (M K N : ℕ) (σSq : ℝ) :
    Measure (Fin M → (Fin K ⊕ Fin N) → ℂ) :=
  Measure.pi fun _ : Fin M ↦ properComplexGaussianMeasure 0 (replicatedRowNoiseCov M K N σSq)

/-- Definitional unfolding of `canonicalChannelNoiseMeasure`. -/
theorem canonicalChannelNoiseMeasure_def (M K N : ℕ) (σSq : ℝ) :
    canonicalChannelNoiseMeasure M K N σSq =
      Measure.pi fun _ : Fin M ↦
        properComplexGaussianMeasure 0 (replicatedRowNoiseCov M K N σSq) := by rfl

/-- `canonicalChannelNoiseMeasure` is a probability measure. -/
instance isProbabilityMeasure_canonicalChannelNoiseMeasure (M K N : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (canonicalChannelNoiseMeasure M K N σSq) := by
  rw [canonicalChannelNoiseMeasure_def]; infer_instance

/-- Channel matrix $\mathbf{S}(\omega) \in \mathbb{C}^{M \times K}$ extracted from the
canonical antenna-row product space. -/
def canonicalChannelMatrix (M K N : ℕ) (ω : Fin M → (Fin K ⊕ Fin N) → ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ ω m (Sum.inl k)

/-- Definitional unfolding of `canonicalChannelMatrix`. -/
theorem canonicalChannelMatrix_def (M K N : ℕ) (ω : Fin M → (Fin K ⊕ Fin N) → ℂ) :
    canonicalChannelMatrix M K N ω = Matrix.of fun m k ↦ ω m (Sum.inl k) := by rfl

/-- Entry evaluation of `canonicalChannelMatrix`. -/
@[simp, grind =]
theorem canonicalChannelMatrix_apply (M K N : ℕ) (ω : Fin M → (Fin K ⊕ Fin N) → ℂ)
    (m : Fin M) (k : Fin K) :
    canonicalChannelMatrix M K N ω m k = ω m (Sum.inl k) := by rfl

/-- Noise matrix $\boldsymbol{\Xi}(\omega) \in \mathbb{C}^{M \times N}$ extracted from the
canonical antenna-row product space. -/
def canonicalNoiseMatrix (M K N : ℕ) (ω : Fin M → (Fin K ⊕ Fin N) → ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m j ↦ ω m (Sum.inr j)

/-- Definitional unfolding of `canonicalNoiseMatrix`. -/
theorem canonicalNoiseMatrix_def (M K N : ℕ) (ω : Fin M → (Fin K ⊕ Fin N) → ℂ) :
    canonicalNoiseMatrix M K N ω = Matrix.of fun m j ↦ ω m (Sum.inr j) := by rfl

/-- Entry evaluation of `canonicalNoiseMatrix`. -/
@[simp, grind =]
theorem canonicalNoiseMatrix_apply (M K N : ℕ) (ω : Fin M → (Fin K ⊕ Fin N) → ℂ)
    (m : Fin M) (j : Fin N) :
    canonicalNoiseMatrix M K N ω m j = ω m (Sum.inr j) := by rfl

/-- Expected $n$-th moment of the partition function $\mathbb{E}_{\mathbf{S}, \mathbf{Y}}
[\mathcal{Z}(\mathbf{Y}, \mathbf{S})^n]$ under the uniform one-hot prior and i.i.d. proper
complex Gaussian channel and noise. -/
def expectedReplicatedPartition (M K N n : ℕ) (σSq : ℝ) : ℝ :=
  ((N : ℝ)⁻¹) ^ K *
    ∑ w₀ : Fin K → Fin N,
      ∫ ω, (partitionFunction M K N σSq
        (equivalentChannelSignal (canonicalChannelMatrix M K N ω)
          (oneHotMatrix K N w₀ (fun _ ↦ 1)) (canonicalNoiseMatrix M K N ω))
        (canonicalChannelMatrix M K N ω)) ^ n ∂(canonicalChannelNoiseMeasure M K N σSq)

/-- Definitional unfolding of `expectedReplicatedPartition`. -/
theorem expectedReplicatedPartition_def (M K N n : ℕ) (σSq : ℝ) :
    expectedReplicatedPartition M K N n σSq =
      ((N : ℝ)⁻¹) ^ K *
        ∑ w₀ : Fin K → Fin N,
          ∫ ω, (partitionFunction M K N σSq
            (equivalentChannelSignal (canonicalChannelMatrix M K N ω)
              (oneHotMatrix K N w₀ (fun _ ↦ 1)) (canonicalNoiseMatrix M K N ω))
            (canonicalChannelMatrix M K N ω)) ^ n
          ∂(canonicalChannelNoiseMeasure M K N σSq) := by rfl

private abbrev replicaCov (M K N n : ℕ) (σSq : ℝ) (w₀ : Fin K → Fin N)
    (w : Fin n → Fin K → Fin N) : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
  let X₀ := oneHotRowConfig K N w₀
  let XHat := fun a ↦ oneHotRowConfig K N (w a)
  replicatedCovarianceBlock ((K : ℝ) / M) σSq (overlapGram X₀ X₀)
    (fun a ↦ overlapGram (XHat a) (XHat a)) (fun a ↦ overlapGram X₀ (XHat a))
    (fun a b ↦ overlapGram (XHat a) (XHat b))

private def replicaDiffLinearMap (K N n : ℕ) (w₀ : Fin K → Fin N)
    (w : Fin n → Fin K → Fin N) :
    Matrix (Fin n × Fin N) (Fin K ⊕ Fin N) ℂ :=
  Matrix.of fun (a, j) idx ↦
    match idx with
    | Sum.inl k => ((oneHotRowConfig K N w₀ k j - oneHotRowConfig K N (w a) k j) : ℂ)
    | Sum.inr j' => if j = j' then 1 else 0

private lemma replicaDiffLinearMap_mulVec (K N n : ℕ) (w₀ : Fin K → Fin N)
    (w : Fin n → Fin K → Fin N) (s : Fin K → ℂ) (ξ : Fin N → ℂ) (a : Fin n) (j : Fin N) :
    (replicaDiffLinearMap K N n w₀ w *ᵥ Sum.elim s ξ) (a, j) =
      (∑ k : Fin K, s k *
        ((oneHotMatrix K N w₀ (fun _ ↦ 1) k j) - (oneHotMatrix K N (w a) (fun _ ↦ 1) k j))) +
        ξ j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, replicaDiffLinearMap,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, oneHotRowConfig_apply, oneHotCodeword_apply,
    oneHotMatrix_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  · simp

private lemma mul_diagonal_conjTranspose_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : Matrix ι κ ℂ) (d : κ → ℂ) (p q : ι) :
    (L * Matrix.diagonal d * Lᴴ) p q = ∑ x : κ, L p x * d x * star (L q x) := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma replicaDiffLinearMap_cov (M K N n : ℕ) (hK : 0 < K) (σSq : ℝ)
    (w₀ : Fin K → Fin N) (w : Fin n → Fin K → Fin N) :
    replicaDiffLinearMap K N n w₀ w * replicatedRowNoiseCov M K N σSq *
        (replicaDiffLinearMap K N n w₀ w)ᴴ =
      replicaCov M K N n σSq w₀ w := by
  let X₀ := oneHotRowConfig K N w₀
  let XHat := fun a ↦ oneHotRowConfig K N (w a)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  ext ⟨a, i⟩ ⟨b, j⟩
  dsimp only [replicaCov]
  rw [replicatedRowNoiseCov_def, mul_diagonal_conjTranspose_apply, replicatedCovarianceBlock_apply,
    Fintype.sum_sum_type]
  have hleft :
      (∑ k : Fin K,
        replicaDiffLinearMap K N n w₀ w (a, i) (Sum.inl k) * ((M : ℝ)⁻¹ : ℂ) *
          star (replicaDiffLinearMap K N n w₀ w (b, j) (Sum.inl k))) =
        (((K : ℝ) / M * (overlapGram X₀ X₀ i j - overlapGram X₀ (XHat b) i j -
          overlapGram X₀ (XHat a) j i +
          (if a = b then overlapGram (XHat a) (XHat a) else overlapGram (XHat a) (XHat b)) i j)) :
          ℂ) := by
    have hsum1 :
        (∑ k : Fin K,
          replicaDiffLinearMap K N n w₀ w (a, i) (Sum.inl k) * ((M : ℝ)⁻¹ : ℂ) *
            star (replicaDiffLinearMap K N n w₀ w (b, j) (Sum.inl k))) =
          Complex.ofReal
            ((M : ℝ)⁻¹ * ∑ k : Fin K, (X₀ k i - XHat a k i) * (X₀ k j - XHat b k j)) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [replicaDiffLinearMap, Matrix.of_apply, Complex.star_def, map_sub,
        Complex.conj_ofReal]; ring
    have hreal :
        (M : ℝ)⁻¹ * ∑ k : Fin K, (X₀ k i - XHat a k i) * (X₀ k j - XHat b k j) =
          (K : ℝ) / M * (overlapGram X₀ X₀ i j - overlapGram X₀ (XHat b) i j -
            overlapGram X₀ (XHat a) j i +
            (if a = b then overlapGram (XHat a) (XHat a) else overlapGram (XHat a) (XHat b))
              i j) := by
      have hblk :
          (if a = b then overlapGram (XHat a) (XHat a) else overlapGram (XHat a) (XHat b)) i j =
            overlapGram (XHat a) (XHat b) i j := by
        by_cases hab : a = b <;> simp [hab]
      rw [hblk]; simp only [overlapGram_apply]
      have hexp :
          ∑ k : Fin K, (X₀ k i - XHat a k i) * (X₀ k j - XHat b k j) =
            (∑ k : Fin K, X₀ k i * X₀ k j) - (∑ k : Fin K, X₀ k i * XHat b k j) -
            (∑ k : Fin K, X₀ k j * XHat a k i) + (∑ k : Fin K, XHat a k i * XHat b k j) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp]; field_simp
    rw [hsum1, hreal]; push_cast; ring
  have hright :
      (∑ j' : Fin N,
        replicaDiffLinearMap K N n w₀ w (a, i) (Sum.inr j') * (σSq : ℂ) *
          star (replicaDiffLinearMap K N n w₀ w (b, j) (Sum.inr j'))) =
        if i = j then (σSq : ℂ) else 0 := by
    simp only [replicaDiffLinearMap, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hij : i = j <;> simp [hij]
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ _) hj
  simp only [Sum.elim_inl, Sum.elim_inr]
  dsimp only [X₀, XHat] at hleft
  rw [hleft, hright]; by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> push_cast <;> ring

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P) ∧
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) with ⟨hsum, hint⟩
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]; rw [integral_add ha_int hint, hsum]
    · simpa only [Finset.sum_insert ha] using ha_int.fun_add hint

/-- The row covariance matrix `replicatedRowNoiseCov` is strictly positive definite when
$M > 0$ and $\sigma^2 > 0$. -/
theorem replicatedRowNoiseCov_posDef {M K N : ℕ} (hM : 0 < M) {σSq : ℝ} (hσ : 0 < σSq) :
    (replicatedRowNoiseCov M K N σSq).PosDef := by
  rw [replicatedRowNoiseCov_def]
  refine Matrix.PosDef.diagonal fun idx ↦ ?_
  rcases idx with k | j
  · simp only [Sum.elim_inl, ← Complex.ofReal_inv]
    exact Complex.zero_lt_real.mpr (inv_pos.mpr (Nat.cast_pos.mpr hM))
  · simp only [Sum.elim_inr]
    exact Complex.zero_lt_real.mpr hσ

/-- Replicated partition expectation on any probability space whose $M$ antenna rows are i.i.d.
proper complex Gaussian with covariance `replicatedRowNoiseCov M K N σSq`. -/
theorem replicatedPartition_expectation_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M K N n : ℕ)
    (hM : 0 < M) (hK : 0 < K) {σSq : ℝ} (hσ : 0 < σSq)
    (S : Ω → Matrix (Fin M) (Fin K) ℂ) (Ξ : Ω → Matrix (Fin M) (Fin N) ℂ)
    (hindep : iIndepFun (fun m ω ↦ Sum.elim (S ω m) (Ξ ω m)) P)
    (hlaw : ∀ m : Fin M, HasLaw (fun ω ↦ Sum.elim (S ω m) (Ξ ω m))
      (properComplexGaussianMeasure 0 (replicatedRowNoiseCov M K N σSq)) P)
    (w₀ : Fin K → Fin N) :
    (replicatedRowNoiseCov M K N σSq).PosDef ∧
      ∫ ω, (partitionFunction M K N σSq
          (equivalentChannelSignal (S ω) (oneHotMatrix K N w₀ (fun _ ↦ 1)) (Ξ ω)) (S ω)) ^ n ∂P =
        ((N : ℝ)⁻¹) ^ (K * n) *
          ∑ w : Fin n → Fin K → Fin N,
            let X₀ := oneHotRowConfig K N w₀
            let XHat := fun a ↦ oneHotRowConfig K N (w a)
            let G := replicatedCovarianceBlock ((K : ℝ) / M) σSq (overlapGram X₀ X₀)
              (fun a ↦ overlapGram (XHat a) (XHat a)) (fun a ↦ overlapGram X₀ (XHat a))
              (fun a b ↦ overlapGram (XHat a) (XHat b))
            (((1 + (σSq⁻¹ : ℂ) • G).det)⁻¹.re) ^ M := by
  refine ⟨replicatedRowNoiseCov_posDef hM hσ, ?_⟩
  let row : Fin M → Ω → (Fin K ⊕ Fin N) → ℂ := fun m ω ↦ Sum.elim (S ω m) (Ξ ω m)
  let g : (Fin n × Fin N → ℂ) → ℝ :=
    fun v ↦ Real.exp (-σSq⁻¹ * ∑ idx : Fin n × Fin N, Complex.normSq (v idx))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_sum_finset Finset.univ _ fun idx _ ↦
        Complex.continuous_normSq.comp (continuous_apply idx)))
  have hmul_cont : ∀ w : Fin n → Fin K → Fin N,
      Continuous (fun v : (Fin K ⊕ Fin N) → ℂ ↦ replicaDiffLinearMap K N n w₀ w *ᵥ v) :=
    fun w ↦ continuous_pi fun idx ↦ continuous_sum_finset Finset.univ _ fun k _ ↦
      continuous_const.mul (continuous_apply k)
  have hpoint :
      ∀ ω, (partitionFunction M K N σSq
          (equivalentChannelSignal (S ω) (oneHotMatrix K N w₀ (fun _ ↦ 1)) (Ξ ω)) (S ω)) ^ n =
        ((N : ℝ)⁻¹) ^ (K * n) *
          ∑ w : Fin n → Fin K → Fin N,
            ∏ m : Fin M, g (replicaDiffLinearMap K N n w₀ w *ᵥ row m ω) := by
    intro ω
    rw [partitionFunction_def, mul_pow, ← pow_mul]; congr 1; rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hexp_eq :
        ∀ a : Fin n,
          Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
            Complex.normSq ((equivalentChannelSignal (S ω) (oneHotMatrix K N w₀ (fun _ ↦ 1))
              (Ξ ω) - S ω * oneHotMatrix K N (w a) (fun _ ↦ 1)) m j)) =
          Real.exp (-σSq⁻¹ * ∑ m : Fin M, ∑ j : Fin N,
            Complex.normSq ((replicaDiffLinearMap K N n w₀ w *ᵥ row m ω) (a, j))) := by
      intro a; congr 2
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      simp only [Matrix.sub_apply, equivalentChannelSignal_apply, Matrix.mul_apply,
        replicaDiffLinearMap_mulVec, row]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp_eq, g]; rw [← Real.exp_sum, ← Real.exp_sum]; congr 1
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hpoint]; rw [integral_const_mul]; congr 1
  have hint_w :
      ∀ w ∈ (Finset.univ : Finset (Fin n → Fin K → Fin N)),
        Integrable (fun ω ↦ ∏ m : Fin M, g (replicaDiffLinearMap K N n w₀ w *ᵥ row m ω)) P := by
    intro w _
    refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun m _ ↦
      (hg_cont.comp (hmul_cont w)).aemeasurable.comp_aemeasurable
        (hlaw m).aemeasurable |>.aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]
    rw [← Real.exp_sum, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    refine Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_pos.mpr hσ).le)
      (Finset.sum_nonneg fun idx _ ↦ Complex.normSq_nonneg _)
  rw [(integral_finset_sum_aux P Finset.univ _ hint_w).1]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let gm : Fin M → ((Fin K ⊕ Fin N) → ℂ) → ℝ :=
    fun _ v ↦ g (replicaDiffLinearMap K N n w₀ w *ᵥ v)
  have hindep_prod := hindep.integral_fun_prod_comp (f := gm)
    (fun m ↦ (hlaw m).aemeasurable)
    (fun _ ↦ (hg_cont.comp (hmul_cont w)).aestronglyMeasurable)
  change (∫ ω, ∏ m : Fin M, gm m (row m ω) ∂P) = _
  rw [hindep_prod]
  have hterm :
      ∀ m : Fin M,
        (∫ ω, gm m (row m ω) ∂P) =
          ((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re := by
    intro m
    have hcov_psd : (replicatedRowNoiseCov M K N σSq).PosSemidef :=
      replicatedRowNoiseCov_posSemidef M K N hσ.le
    have haff := (hlaw m).affine_properComplexGaussianMeasure hcov_psd
      (replicaDiffLinearMap K N n w₀ w) 0
    simp only [Matrix.mulVec_zero, add_zero] at haff
    change (∫ ω, g (replicaDiffLinearMap K N n w₀ w *ᵥ Sum.elim (S ω m) (Ξ ω m)) ∂P) = _
    rw [← integral_map haff.aemeasurable hg_cont.aestronglyMeasurable, haff.map_eq,
      replicaDiffLinearMap_cov M K N n hK σSq w₀ w]
    exact replicatedGaussianChannelFactor_eq_of_posSemidef _ (by
      rw [← replicaDiffLinearMap_cov M K N n hK σSq w₀ w]
      exact hcov_psd.mul_mul_conjTranspose_same _) hσ
  have hprod :
      (∏ m : Fin M, ∫ ω, gm m (row m ω) ∂P) =
        (((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re) ^ M := by
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hprod

/-- Exact integer-$n$ replicated partition expectation (`\label{EZn}`, Eq. 30), certifying
positive-definiteness of the row noise covariance, strict positivity of the replicated partition
moment, and its factorization across $M$ independent antenna rows into
$\det(\mathbf{I}_{Nn} + \sigma^{-2}\mathbf{G})^{-M}$ in terms of the overlap matrices
$\mathbf{C}, \mathbf{Q}^{(a)}, \mathbf{M}^{(a)}, \mathbf{T}^{(ab)}$. -/
theorem replicatedPartition_expectation_eq (M K N n : ℕ)
    (hM : 0 < M) (hK : 0 < K) (hN : 0 < N) {σSq : ℝ} (hσ : 0 < σSq) :
    (replicatedRowNoiseCov M K N σSq).PosDef ∧
      0 < expectedReplicatedPartition M K N n σSq ∧
      expectedReplicatedPartition M K N n σSq =
        ((N : ℝ)⁻¹) ^ (K * (n + 1)) *
          ∑ w₀ : Fin K → Fin N, ∑ w : Fin n → Fin K → Fin N,
            let X₀ := oneHotRowConfig K N w₀
            let XHat := fun a ↦ oneHotRowConfig K N (w a)
            let G := replicatedCovarianceBlock ((K : ℝ) / M) σSq (overlapGram X₀ X₀)
              (fun a ↦ overlapGram (XHat a) (XHat a)) (fun a ↦ overlapGram X₀ (XHat a))
              (fun a b ↦ overlapGram (XHat a) (XHat b))
            (((1 + (σSq⁻¹ : ℂ) • G).det)⁻¹.re) ^ M := by
  let μ := properComplexGaussianMeasure 0 (replicatedRowNoiseCov M K N σSq)
  let P := canonicalChannelNoiseMeasure M K N σSq
  have hrow_eq :
      ∀ m (ω : Fin M → (Fin K ⊕ Fin N) → ℂ),
        Sum.elim (canonicalChannelMatrix M K N ω m) (canonicalNoiseMatrix M K N ω m) = ω m :=
    fun m ω ↦ by ext idx; cases idx <;> rfl
  have hindep :
      iIndepFun (fun m (ω : Fin M → (Fin K ⊕ Fin N) → ℂ) ↦
        Sum.elim (canonicalChannelMatrix M K N ω m) (canonicalNoiseMatrix M K N ω m)) P := by
    simp_rw [hrow_eq]; exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw :
      ∀ m : Fin M,
        HasLaw (fun (ω : Fin M → (Fin K ⊕ Fin N) → ℂ) ↦
          Sum.elim (canonicalChannelMatrix M K N ω m) (canonicalNoiseMatrix M K N ω m)) μ P :=
    fun m ↦ by
      simp_rw [hrow_eq]
      exact HasLaw.mk (measurable_pi_apply m).aemeasurable
        ((MeasureTheory.measurePreserving_eval _ m).map_eq)
  have hinner :
      ∀ w₀ : Fin K → Fin N,
        (∫ ω, (partitionFunction M K N σSq
          (equivalentChannelSignal (canonicalChannelMatrix M K N ω)
            (oneHotMatrix K N w₀ (fun _ ↦ 1)) (canonicalNoiseMatrix M K N ω))
          (canonicalChannelMatrix M K N ω)) ^ n ∂(canonicalChannelNoiseMeasure M K N σSq)) =
        ((N : ℝ)⁻¹) ^ (K * n) *
          ∑ w : Fin n → Fin K → Fin N,
            (((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re) ^ M :=
    fun w₀ ↦ (replicatedPartition_expectation_eq_of_hasLaw P M K N n hM hK hσ
      (canonicalChannelMatrix M K N) (canonicalNoiseMatrix M K N) hindep hlaw w₀).2
  have heq : expectedReplicatedPartition M K N n σSq =
      ((N : ℝ)⁻¹) ^ (K * (n + 1)) *
        ∑ w₀ : Fin K → Fin N, ∑ w : Fin n → Fin K → Fin N,
          (((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re) ^ M := by
    rw [expectedReplicatedPartition_def]
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, Nat.mul_add, mul_one, add_comm K (K * n)]
  have hterm_pos : ∀ w₀ : Fin K → Fin N, ∀ w : Fin n → Fin K → Fin N,
      0 < (((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re) ^ M := by
    intro w₀ w
    have hcov_psd : (replicatedRowNoiseCov M K N σSq).PosSemidef :=
      replicatedRowNoiseCov_posSemidef M K N hσ.le
    have hG_psd : (replicaCov M K N n σSq w₀ w).PosSemidef := by
      rw [← replicaDiffLinearMap_cov M K N n hK σSq w₀ w]
      exact hcov_psd.mul_mul_conjTranspose_same _
    have hP_pd : (1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).PosDef := by
      refine posDef_add_posSemidef Matrix.PosDef.one ?_
      rw [← Complex.ofReal_inv]
      exact hG_psd.smul (Complex.zero_le_real.mpr (inv_pos.mpr hσ).le)
    have hdet_pos : 0 < (1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det.re :=
      (Complex.pos_iff.mp hP_pd.det_pos).1
    have hdet_im : (1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det.im = 0 :=
      (Complex.pos_iff.mp hP_pd.det_pos).2.symm
    have hinv_pos : 0 < ((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re := by
      have hdet_eq : (1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det =
          ((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det.re : ℂ) :=
        Complex.ext rfl hdet_im
      rw [hdet_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_pos.mpr hdet_pos
    exact pow_pos hinv_pos M
  have hpos : 0 < expectedReplicatedPartition M K N n σSq := by
    rw [heq]
    have hN_inv : 0 < ((N : ℝ)⁻¹) ^ (K * (n + 1)) := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) _
    have hsum_pos : 0 < ∑ w₀ : Fin K → Fin N, ∑ w : Fin n → Fin K → Fin N,
        (((1 + (σSq⁻¹ : ℂ) • replicaCov M K N n σSq w₀ w).det)⁻¹.re) ^ M :=
      Finset.sum_pos
        (fun w₀ _ ↦ Finset.sum_pos (fun w _ ↦ hterm_pos w₀ w)
          ⟨fun _ _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩)
        ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩
    exact mul_pos hN_inv hsum_pos
  exact ⟨replicatedRowNoiseCov_posDef hM hσ, hpos, heq⟩

end GaussianChannelFactorAndReplication

end Papers.arxiv_2306_15193

end
