module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhili Xiao, Shantanu Chakrabartty, "A
   Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear
   Decomposition", arXiv:2304.09242 (v1), https://arxiv.org/abs/2304.09242. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2304_09242.ExpectedCorrelators

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Moments.Covariance

/-!
# Walsh–Hadamard Transform, Isometric Embeddings, and Non-Gaussian Asymptotics

This module formalizes Section 3 of Zhili Xiao and Shantanu
Chakrabartty, *"A Framework for Analyzing Cross-correlators using Price's Theorem and
Piecewise-Linear Decomposition"* (`arXiv:2304.09242v1`):

1. **Isometric Embeddings and Strong Law of Large Numbers (Lemma 3,
   Eq. `\eqref{eqn:transformed_R}`)**: inner-product and empirical cross-correlator invariance
   `inner_mulVec_of_transpose_mul_eq_one` and `empiricalCorrelator_mulVec_of_transpose_mul_eq_one`
   under any isometric linear map $U^\top U = I_N$, preservation of zero mean
   `integral_mulVec_eq_zero`, and almost-sure convergence `isometric_embedding_slln` of
   $\frac{1}{N}\langle \Phi_N(\mathbf{X}_N), \Phi_N(\mathbf{Y}_N)\rangle \to R$ as $N \to \infty$.
2. **Normalized Sylvester–Hadamard Transform (`whtMatrix`, Eq. `\eqref{eqn:hadamard matrix}`)**:
   normalized orthogonal symmetric matrices $H_j = 2^{-j/2} \mathrm{sylvesterMatrix}\ j$ of order
   $2^j$, explicit $4 \times 4$ matrix `whtMatrix_two_eq` matching Eq. `(29)`, DC row summation
   `whtMatrix_mulVec_zero`, and the exact $+1$/$-1$ half-support partition
   `card_sylvesterMatrix_row_pos_neg` and `whtMatrix_mulVec_of_ne_zero` repairing Eqs. `(30)`
   and `(31)` for non-DC rows.
3. **2D Lindeberg–Feller CLT for WHT Entries (Lemma 4) and Asymptotic PWL
   Invariance**: joint convergence in distribution `tendstoInDistribution_whtPair` of any entry
   sequence $(x'_{j, i_j}, y'_{j, i_j})$ of $\mathcal{H}_{2^j}(\mathbf{x}),
   \mathcal{H}_{2^j}(\mathbf{y})$ to the bivariate Gaussian $\mathcal{N}(0, \Sigma)$ for arbitrary
   zero-mean finite-variance i.i.d. inputs, together with asymptotic convergence of expected
   piecewise-linear correlators `tendsto_integral_pwlCorrelator_whtPair` to
   `pwlExpectedOutput L w α R`.

## Main declarations

* `Papers.arxiv_2304_09242.inner_mulVec_of_transpose_mul_eq_one`,
  `Papers.arxiv_2304_09242.empiricalCorrelator_mulVec_of_transpose_mul_eq_one`,
  `Papers.arxiv_2304_09242.integral_mulVec_eq_zero`,
  `Papers.arxiv_2304_09242.isometric_embedding_slln`: Lemma 3.
* `Papers.arxiv_2304_09242.whtMatrix`, `Papers.arxiv_2304_09242.isSymm_whtMatrix`,
  `Papers.arxiv_2304_09242.whtMatrix_mul_transpose`,
  `Papers.arxiv_2304_09242.whtMatrix_transpose_mul`,
  `Papers.arxiv_2304_09242.whtMatrix_mul_self`,
  `Papers.arxiv_2304_09242.empiricalCorrelator_whtMatrix`,
  `Papers.arxiv_2304_09242.whtMatrix_two_eq`, `Papers.arxiv_2304_09242.whtMatrix_mulVec_zero`,
  `Papers.arxiv_2304_09242.card_sylvesterMatrix_row_pos_neg`,
  `Papers.arxiv_2304_09242.whtMatrix_mulVec_of_ne_zero`: normalized WHT and row structure.
* `Papers.arxiv_2304_09242.whtCovMatrix`, `Papers.arxiv_2304_09242.posSemidef_whtCovMatrix`,
  `Papers.arxiv_2304_09242.whtPair`, `Papers.arxiv_2304_09242.tendstoInDistribution_whtPair`,
  `Papers.arxiv_2304_09242.tendsto_integral_pwlCorrelator_whtPair`: Lemma 4 CLT and PWL
  expectation invariance.

## Source correspondence

* `\label{lem3}`, `\label{eqn:transformed_R}` (`template.tex`, lines 412–421):
  `inner_mulVec_of_transpose_mul_eq_one`, `empiricalCorrelator_mulVec_of_transpose_mul_eq_one`,
  `integral_mulVec_eq_zero`, `isometric_embedding_slln`.
* `\label{eqn:hadamard matrix}` (`template.tex`, lines 423–433):
  `whtMatrix`, `isSymm_whtMatrix`, `whtMatrix_mul_transpose`, `whtMatrix_two_eq`.
* `\label{lem4}` (`template.tex`, lines 439–468):
  `whtMatrix_mulVec_zero`, `card_sylvesterMatrix_row_pos_neg`, `whtMatrix_mulVec_of_ne_zero`,
  `tendstoInDistribution_whtPair`, `tendsto_integral_pwlCorrelator_whtPair`.

## Formalization Notes

* Non-DC row formulas in Lemma 4 (`template.tex`, Eqs. `(30)` and `(31)`, lines 441–447 and
  458–464): Eq. `(30)` writes $\frac{1}{\sqrt{N}}(\sum_{n=1}^{N/2} x_n - \sum_{n=1}^{N/2} x_n)$
  for $n \neq 1$ (which vanishes identically when both sums range over the same half-block) and
  Eq. `(31)` writes $x_n' = \frac{1}{\sqrt{2}}\sqrt{\frac{N}{2}}(\bar{x}_{N/2} - \bar{y}_{N/2})$
  (referencing $\bar{y}_{N/2}$ in the formula for $x_n'$). For row $i \neq 0$ of $H_{j+1}$, the
  entries partition $\{0, \dots, 2^{j+1}-1\}$ into two disjoint index subsets $S_i^+$ and $S_i^-$
  of cardinality $2^j$ each (`card_sylvesterMatrix_row_pos_neg`), giving
  $(H_{j+1}\mathbf{x})_i = 2^{-(j+1)/2}(\sum_{k \in S_i^+} x_k - \sum_{k \in S_i^-} x_k) =
  2^{-1/2} \sqrt{2^j}(\bar{x}_{S_i^+} - \bar{x}_{S_i^-})$ (`whtMatrix_mulVec_of_ne_zero`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_09242

/-! ### 1. Isometric Embeddings and Lemma 3 -/

section IsometricEmbeddings

/-- Any matrix $U \in \mathbb{R}^{M \times N}$ with $U^\top U = I_N$ preserves the Euclidean dot
product: $\langle U \mathbf{x}, U \mathbf{y}\rangle = \langle \mathbf{x}, \mathbf{y}\rangle$. -/
theorem inner_mulVec_of_transpose_mul_eq_one {M N : ℕ}
    {U : Matrix (Fin M) (Fin N) ℝ} (hU : Uᵀ * U = 1) (x y : Fin N → ℝ) :
    dotProduct (U.mulVec x) (U.mulVec y) = dotProduct x y := by
  calc
    dotProduct (U.mulVec x) (U.mulVec y)
        = Matrix.vecMul (U.mulVec x) U ⬝ᵥ y := Matrix.dotProduct_mulVec (U.mulVec x) U y
    _ = Uᵀ.mulVec (U.mulVec x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = (Uᵀ * U).mulVec x ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ y := by rw [hU, Matrix.one_mulVec]

/-- Any isometric matrix $U \in \mathbb{R}^{M \times N}$ ($U^\top U = I_N$) preserves the
normalized inner product $\frac{1}{N}\langle U \mathbf{x}, U \mathbf{y}\rangle =
\mathrm{empiricalCorrelator}\ \mathbf{x}\ \mathbf{y}$. -/
theorem empiricalCorrelator_mulVec_of_transpose_mul_eq_one {M N : ℕ}
    {U : Matrix (Fin M) (Fin N) ℝ} (hU : Uᵀ * U = 1) (x y : Fin N → ℝ) :
    (N : ℝ)⁻¹ * dotProduct (U.mulVec x) (U.mulVec y) = empiricalCorrelator x y := by
  rw [inner_mulVec_of_transpose_mul_eq_one hU x y, empiricalCorrelator_def]
  rfl

/-- Any linear map $U : \mathbb{R}^N \to \mathbb{R}^M$ maps zero-mean integrable random vectors to
zero-mean random vectors. -/
theorem integral_mulVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M N : ℕ}
    (U : Matrix (Fin M) (Fin N) ℝ) {X : Ω → Fin N → ℝ}
    (hX_int : ∀ k : Fin N, Integrable (fun ω ↦ X ω k) P)
    (hX_mean : ∀ k : Fin N, ∫ ω, X ω k ∂P = 0) (m : Fin M) :
    ∫ ω, U.mulVec (X ω) m ∂P = 0 := by
  simp_rw [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hX_int k).const_mul (U m k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul, hX_mean k, mul_zero]

/-- Strong law of large numbers under isometric embeddings: for i.i.d. zero-mean unit-variance
random pairs $(X_n, Y_n)$ with Pearson correlation $R$ and any sequence of isometric linear
embeddings $U_N \in \mathbb{R}^{M_N \times N}$ ($U_N^\top U_N = I_N$), the scaled transformed inner
product $\frac{1}{N}\langle U_N \mathbf{X}_N, U_N \mathbf{Y}_N\rangle$ converges almost surely to
$R$ as $N \to \infty$. -/
theorem isometric_embedding_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hident : ∀ n, IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hindep : Pairwise (Function.onFun (IndepFun · · P) (fun n ω ↦ (X n ω, Y n ω))))
    (hX_lp : MemLp (X 0) 2 P) (hY_lp : MemLp (Y 0) 2 P)
    (hX_mean : ∫ ω, X 0 ω ∂P = 0) (hY_mean : ∫ ω, Y 0 ω ∂P = 0)
    (hX_var : variance (X 0) P = 1) (hY_var : variance (Y 0) P = 1)
    {M : ℕ → ℕ} (U : (N : ℕ) → Matrix (Fin (M N)) (Fin N) ℝ)
    (hU : ∀ N, (U N)ᵀ * U N = 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        dotProduct ((U N).mulVec (fun k : Fin N ↦ X k ω))
          ((U N).mulVec (fun k : Fin N ↦ Y k ω)))
      atTop (𝓝 (pearsonCorr (X 0) (Y 0) P)) := by
  have hprod : ∫ ω, X 0 ω * Y 0 ω ∂P = pearsonCorr (X 0) (Y 0) P :=
    (pearsonCorr_eq_integral_mul_of_zero_mean_unit_var hX_lp hY_lp
      hX_mean hY_mean hX_var hY_var).symm
  have hslln := empiricalCorrelator_tendsto_ae (fun n ω ↦ (X n ω, Y n ω))
    (hX_lp.integrable_mul hY_lp) hindep hident
  filter_upwards [hslln] with ω hω
  rw [hprod] at hω
  refine hω.congr fun N ↦ ?_
  exact (empiricalCorrelator_mulVec_of_transpose_mul_eq_one (hU N)
    (fun k : Fin N ↦ X k ω) (fun k : Fin N ↦ Y k ω)).symm

end IsometricEmbeddings

/-! ### 2. Normalized Walsh–Hadamard Transform and Row Structure -/

section NormalizedWHT

/-- The normalized Sylvester–Hadamard matrix $H_j = 2^{-j/2} \mathrm{sylvesterMatrix}\ j$ of
dimension $2^j \times 2^j$. -/
def whtMatrix (j : ℕ) : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ :=
  (√((2 ^ j : ℕ) : ℝ))⁻¹ • Matrix.sylvesterMatrix j

/-- Definitional unfolding of `whtMatrix`. -/
theorem whtMatrix_def (j : ℕ) :
    whtMatrix j = (√((2 ^ j : ℕ) : ℝ))⁻¹ • Matrix.sylvesterMatrix j := rfl

/-- Entrywise evaluation of `whtMatrix j`. -/
@[simp]
theorem whtMatrix_apply (j : ℕ) (i k : Fin (2 ^ j)) :
    whtMatrix j i k = (√((2 ^ j : ℕ) : ℝ))⁻¹ * Matrix.sylvesterMatrix j i k := rfl

/-- Every normalized Walsh–Hadamard matrix is symmetric. -/
theorem isSymm_whtMatrix (j : ℕ) : (whtMatrix j).IsSymm := by
  rw [whtMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, (Matrix.isSymm_sylvesterMatrix j).eq]

/-- Orthogonality of the normalized Walsh–Hadamard matrix: $H_j H_j^\top = I_{2^j}$. -/
theorem whtMatrix_mul_transpose (j : ℕ) :
    whtMatrix j * (whtMatrix j)ᵀ = 1 := by
  have hpos : (0 : ℝ) < (2 ^ j : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos j)
  rw [whtMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sylvesterMatrix_mul_transpose, smul_smul, smul_smul]
  have hsq : √((2 ^ j : ℕ) : ℝ) * √((2 ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) :=
    Real.mul_self_sqrt hpos.le
  have hne : √((2 ^ j : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : (√((2 ^ j : ℕ) : ℝ))⁻¹ * (√((2 ^ j : ℕ) : ℝ))⁻¹ * ((2 ^ j : ℕ) : ℝ) = 1 := by
    conv_lhs => rhs; rw [← hsq]
    rw [← mul_assoc, mul_assoc (√((2 ^ j : ℕ) : ℝ))⁻¹, inv_mul_cancel₀ hne,
      mul_one, inv_mul_cancel₀ hne]
  rw [h1, one_smul]

/-- Involutivity of the normalized Walsh–Hadamard matrix: $H_j^2 = I_{2^j}$. -/
theorem whtMatrix_mul_self (j : ℕ) :
    whtMatrix j * whtMatrix j = 1 := by
  have h := whtMatrix_mul_transpose j
  rwa [(isSymm_whtMatrix j).eq] at h

/-- Left-orthogonality of the normalized Walsh–Hadamard matrix: $H_j^\top H_j = I_{2^j}$. -/
theorem whtMatrix_transpose_mul (j : ℕ) :
    (whtMatrix j)ᵀ * whtMatrix j = 1 := by
  rw [(isSymm_whtMatrix j).eq]
  exact whtMatrix_mul_self j

/-- The normalized Walsh–Hadamard transform preserves the empirical cross-correlator. -/
theorem empiricalCorrelator_whtMatrix (j : ℕ) (x y : Fin (2 ^ j) → ℝ) :
    empiricalCorrelator ((whtMatrix j).mulVec x) ((whtMatrix j).mulVec y) =
      empiricalCorrelator x y := by
  rw [empiricalCorrelator_def]
  exact empiricalCorrelator_mulVec_of_transpose_mul_eq_one (whtMatrix_transpose_mul j) x y

/-- Explicit $4 \times 4$ normalized Walsh–Hadamard matrix $H_2$:
$$H_2 = \frac{1}{2} \begin{pmatrix}
1 & 1 & 1 & 1 \\
1 & -1 & 1 & -1 \\
1 & 1 & -1 & -1 \\
1 & -1 & -1 & 1
\end{pmatrix}.$$ -/
theorem whtMatrix_two_eq :
    whtMatrix 2 =
      (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := by
  have hsqrt4 : √((2 ^ 2 : ℕ) : ℝ) = 2 := by
    rw [show ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs0 : (@finProdFinEquiv (2 ^ 1) 2).symm (0 : Fin 4) = (0, 0) :=
    (@finProdFinEquiv (2 ^ 1) 2).symm_apply_eq.mpr rfl
  have hs1 : (@finProdFinEquiv (2 ^ 1) 2).symm (1 : Fin 4) = (0, 1) :=
    (@finProdFinEquiv (2 ^ 1) 2).symm_apply_eq.mpr rfl
  have hs2 : (@finProdFinEquiv (2 ^ 1) 2).symm (2 : Fin 4) = (1, 0) :=
    (@finProdFinEquiv (2 ^ 1) 2).symm_apply_eq.mpr rfl
  have hs3 : (@finProdFinEquiv (2 ^ 1) 2).symm (3 : Fin 4) = (1, 1) :=
    (@finProdFinEquiv (2 ^ 1) 2).symm_apply_eq.mpr rfl
  ext i k
  simp only [whtMatrix_apply, hsqrt4, Matrix.smul_apply, smul_eq_mul, one_div]
  congr 1
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.sylvesterMatrix_succ_apply 1, Matrix.sylvesterMatrix_one_apply,
      hs0, hs1, hs2, hs3]

/-- Row `0` of `Matrix.sylvesterMatrix j` consists entirely of `1`s. -/
theorem sylvesterMatrix_zero_row (j : ℕ) (k : Fin (2 ^ j)) :
    Matrix.sylvesterMatrix j 0 k = 1 := by
  induction j with
  | zero => exact Matrix.sylvesterMatrix_zero_apply 0 k
  | succ j ih =>
      rw [Matrix.sylvesterMatrix_succ_apply]
      have h0 : (@finProdFinEquiv (2 ^ j) 2).symm ((0 : Fin (2 ^ (j + 1))) : Fin (2 ^ j * 2)) =
          (⟨0, pow_pos two_pos j⟩, (0 : Fin 2)) := by
        refine (@finProdFinEquiv (2 ^ j) 2).symm_apply_eq.mpr ?_
        ext
        simp [finProdFinEquiv]
      simp [h0, ih]

/-- The `0`-th (DC) entry of the normalized Walsh–Hadamard transform is
$\frac{1}{\sqrt{2^j}} \sum_{k=0}^{2^j - 1} x_k$. -/
theorem whtMatrix_mulVec_zero (j : ℕ) (x : Fin (2 ^ j) → ℝ) :
    (whtMatrix j).mulVec x 0 = (√((2 ^ j : ℕ) : ℝ))⁻¹ * ∑ k : Fin (2 ^ j), x k := by
  simp only [Matrix.mulVec, dotProduct, whtMatrix_apply, sylvesterMatrix_zero_row, mul_one,
    Finset.mul_sum]

/-- Every non-DC row ($i \neq 0$) of `Matrix.sylvesterMatrix (j + 1)` has zero row sum. -/
theorem sum_sylvesterMatrix_row_of_ne_zero (j : ℕ) {i : Fin (2 ^ (j + 1))} (hi : i ≠ 0) :
    ∑ k : Fin (2 ^ (j + 1)), Matrix.sylvesterMatrix (j + 1) i k = 0 := by
  have horth := congrFun (congrFun (Matrix.sylvesterMatrix_mul_transpose (j + 1)) i) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sylvesterMatrix_zero_row, mul_one,
    Matrix.smul_apply, Matrix.one_apply, hi, ↓reduceIte, smul_eq_mul, mul_zero] at horth
  exact horth

/-- For every non-DC row ($i \neq 0$) of `Matrix.sylvesterMatrix (j + 1)`, the $+1$ entries and
$-1$ entries partition `Fin (2 ^ (j + 1))` into two disjoint subsets of cardinality $2^j$ each. -/
theorem card_sylvesterMatrix_row_pos_neg (j : ℕ) {i : Fin (2 ^ (j + 1))} (hi : i ≠ 0) :
    (Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
      Matrix.sylvesterMatrix (j + 1) i k = 1).card = 2 ^ j ∧
    (Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
      Matrix.sylvesterMatrix (j + 1) i k = -1).card = 2 ^ j := by
  classical
  let sPos := Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
    Matrix.sylvesterMatrix (j + 1) i k = 1
  let sNeg := Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
    Matrix.sylvesterMatrix (j + 1) i k = -1
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    linarith
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sPos,
      sNeg]
    exact Matrix.sylvesterMatrix_entry_eq_one_or_neg_one (j + 1) i k
  have hcard : sPos.card + sNeg.card = 2 ^ (j + 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ k : Fin (2 ^ (j + 1)), Matrix.sylvesterMatrix (j + 1) i k =
      (sPos.card : ℝ) - (sNeg.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ sPos, Matrix.sylvesterMatrix (j + 1) i k = (sPos.card : ℝ) := by
      have hc : ∑ k ∈ sPos, Matrix.sylvesterMatrix (j + 1) i k = ∑ _ ∈ sPos, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ k ∈ sNeg, Matrix.sylvesterMatrix (j + 1) i k = -(sNeg.card : ℝ) := by
      have hc : ∑ k ∈ sNeg, Matrix.sylvesterMatrix (j + 1) i k = ∑ _ ∈ sNeg, (-1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2]
    ring
  have hzero := sum_sylvesterMatrix_row_of_ne_zero j hi
  rw [hsum] at hzero
  have heq_nat : sPos.card = sNeg.card := by
    exact_mod_cast (sub_eq_zero.mp hzero)
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  exact ⟨by linarith, by linarith⟩

/-- Half-support difference formula for non-DC rows ($i \neq 0$) of the normalized
Walsh–Hadamard transform:
$$(H_{j+1}\mathbf{x})_i = \frac{1}{\sqrt{2^{j+1}}}\left(\sum_{k \in S_i^+} x_k -
\sum_{k \in S_i^-} x_k\right) = \frac{1}{\sqrt{2}}\sqrt{2^j}\left(
\frac{1}{2^j}\sum_{k \in S_i^+} x_k - \frac{1}{2^j}\sum_{k \in S_i^-} x_k\right).$$ -/
theorem whtMatrix_mulVec_of_ne_zero (j : ℕ) {i : Fin (2 ^ (j + 1))} (hi : i ≠ 0)
    (x : Fin (2 ^ (j + 1)) → ℝ) :
    let sPos := Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
      Matrix.sylvesterMatrix (j + 1) i k = 1
    let sNeg := Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
      Matrix.sylvesterMatrix (j + 1) i k = -1
    (whtMatrix (j + 1)).mulVec x i =
      (√((2 ^ (j + 1) : ℕ) : ℝ))⁻¹ * ((∑ k ∈ sPos, x k) - (∑ k ∈ sNeg, x k)) ∧
    (whtMatrix (j + 1)).mulVec x i =
      (√2)⁻¹ * √((2 ^ j : ℕ) : ℝ) *
        (((2 ^ j : ℕ) : ℝ)⁻¹ * (∑ k ∈ sPos, x k) - ((2 ^ j : ℕ) : ℝ)⁻¹ * (∑ k ∈ sNeg, x k)) ∧
    sPos.card = 2 ^ j ∧ sNeg.card = 2 ^ j := by
  classical
  dsimp only
  let sPos := Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
    Matrix.sylvesterMatrix (j + 1) i k = 1
  let sNeg := Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦
    Matrix.sylvesterMatrix (j + 1) i k = -1
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    linarith
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sPos,
      sNeg]
    exact Matrix.sylvesterMatrix_entry_eq_one_or_neg_one (j + 1) i k
  have hpart1 : (whtMatrix (j + 1)).mulVec x i =
      (√((2 ^ (j + 1) : ℕ) : ℝ))⁻¹ * ((∑ k ∈ sPos, x k) - (∑ k ∈ sNeg, x k)) := by
    simp only [Matrix.mulVec, dotProduct, whtMatrix_apply, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ sPos, Matrix.sylvesterMatrix (j + 1) i k * x k = ∑ k ∈ sPos, x k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, one_mul]
    have h2 : ∑ k ∈ sNeg, Matrix.sylvesterMatrix (j + 1) i k * x k = -∑ k ∈ sNeg, x k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]; ring
    rw [h1, h2]
    ring
  refine ⟨hpart1, ?_⟩
  rw [hpart1]
  have hpow : ((2 ^ (j + 1) : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) * 2 := by
    push_cast
    ring
  have hpos_j : (0 : ℝ) < (2 ^ j : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos j)
  have hsq : √((2 ^ j : ℕ) : ℝ) * √((2 ^ j : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) :=
    Real.mul_self_sqrt hpos_j.le
  have hne : √((2 ^ j : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos_j).ne'
  rw [hpow, Real.sqrt_mul hpos_j.le, mul_inv]
  have hscalar : (√((2 ^ j : ℕ) : ℝ))⁻¹ * (√2)⁻¹ =
      (√2)⁻¹ * √((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ)⁻¹ := by
    conv_rhs => rhs; rw [← hsq]
    rw [mul_inv, ← mul_assoc ((√2)⁻¹ * √((2 ^ j : ℕ) : ℝ)),
      mul_assoc (√2)⁻¹, mul_inv_cancel₀ hne, mul_one, mul_comm]
  rw [hscalar, mul_assoc ((√2)⁻¹ * √((2 ^ j : ℕ) : ℝ)), mul_sub]
  exact ⟨rfl, card_sylvesterMatrix_row_pos_neg j hi⟩

end NormalizedWHT

/-! ### 3. Lemma 4 (2D Lindeberg–Feller CLT) and Asymptotic PWL Expectation -/

section LemmaFourAndPWL

/-- $2 \times 2$ covariance matrix $\begin{pmatrix} \sigma_x^2 & C_{xy} \\ C_{xy} & \sigma_y^2
\end{pmatrix}$ for bivariate inputs with variances $\sigma_x^2, \sigma_y^2$ and covariance
$C_{xy}$. -/
def whtCovMatrix (σxSq σySq Cxy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σxSq, Cxy; Cxy, σySq]

/-- Definitional entry evaluation of `whtCovMatrix`. -/
@[simp]
theorem whtCovMatrix_apply (σxSq σySq Cxy : ℝ) (a b : Fin 2) :
    whtCovMatrix σxSq σySq Cxy a b =
      if a = 0 then (if b = 0 then σxSq else Cxy) else (if b = 0 then Cxy else σySq) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- When $C_{xy}^2 \le \sigma_x^2 \sigma_y^2$ and $\sigma_x^2, \sigma_y^2 \ge 0$, `whtCovMatrix`
is positive semidefinite. -/
theorem posSemidef_whtCovMatrix {σxSq σySq Cxy : ℝ} (hx : 0 ≤ σxSq) (hy : 0 ≤ σySq)
    (hdet : Cxy ^ 2 ≤ σxSq * σySq) :
    (whtCovMatrix σxSq σySq Cxy).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, whtCovMatrix_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    by_cases hx0 : σxSq = 0
    · subst hx0
      have hc0 : Cxy = 0 := by nlinarith [sq_nonneg Cxy]
      subst hc0
      nlinarith [sq_nonneg (u 1)]
    · have hx_pos : 0 < σxSq := lt_of_le_of_ne hx (Ne.symm hx0)
      have hquad : 0 ≤ (σxSq * u 0 + Cxy * u 1) ^ 2 + (σxSq * σySq - Cxy ^ 2) * u 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
      have hid : σxSq * (u 0 * (σxSq * u 0 + Cxy * u 1) + u 1 * (Cxy * u 0 + σySq * u 1)) =
          (σxSq * u 0 + Cxy * u 1) ^ 2 + (σxSq * σySq - Cxy ^ 2) * u 1 ^ 2 := by ring
      nlinarith

/-- The $i$-th transformed pair $(x'_{j, i}, y'_{j, i}) \in \mathbb{R}^2$ under the normalized
Walsh–Hadamard transform of order $2^j$. -/
def whtPair {Ω : Type*} (X Y : ℕ → Ω → ℝ) (j : ℕ) (i : Fin (2 ^ j)) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ X k ω) i,
      (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ Y k ω) i]

/-- Coordinate evaluation of `whtPair`. -/
@[simp]
theorem whtPair_apply_zero {Ω : Type*} (X Y : ℕ → Ω → ℝ) (j : ℕ) (i : Fin (2 ^ j)) (ω : Ω) :
    whtPair X Y j i ω 0 = (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ X k ω) i := rfl

/-- Coordinate evaluation of `whtPair`. -/
@[simp]
theorem whtPair_apply_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (j : ℕ) (i : Fin (2 ^ j)) (ω : Ω) :
    whtPair X Y j i ω 1 = (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ Y k ω) i := rfl

private lemma whtPair_eq_sum {Ω : Type*} (X Y : ℕ → Ω → ℝ) (j : ℕ) (i : Fin (2 ^ j)) (ω : Ω) :
    whtPair X Y j i ω =
      ∑ m ∈ Finset.range (2 ^ j),
        if hm : m < 2 ^ j then
          (whtMatrix j i ⟨m, hm⟩) • (WithLp.toLp 2 ![X m ω, Y m ω] : EuclideanSpace ℝ (Fin 2))
        else 0 := by
  ext a
  change (EuclideanSpace.proj (𝕜 := ℝ) a) (whtPair X Y j i ω) =
    (EuclideanSpace.proj (𝕜 := ℝ) a) (∑ m ∈ Finset.range (2 ^ j),
      if hm : m < 2 ^ j then
        (whtMatrix j i ⟨m, hm⟩) • (WithLp.toLp 2 ![X m ω, Y m ω] : EuclideanSpace ℝ (Fin 2))
      else 0)
  rw [map_sum]
  have hsum_term :
      (∑ m ∈ Finset.range (2 ^ j),
        (EuclideanSpace.proj (𝕜 := ℝ) a) (if hm : m < 2 ^ j then
          (whtMatrix j i ⟨m, hm⟩) • (WithLp.toLp 2 ![X m ω, Y m ω] : EuclideanSpace ℝ (Fin 2))
        else 0)) =
      ∑ m ∈ Finset.range (2 ^ j),
        if hm : m < 2 ^ j then
          (whtMatrix j i ⟨m, hm⟩) * (WithLp.toLp 2 ![X m ω, Y m ω] : EuclideanSpace ℝ (Fin 2)) a
        else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · simp [smul_eq_mul]
    · simp
  rw [hsum_term]
  fin_cases a
  · change (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ X k ω) i =
      ∑ m ∈ Finset.range (2 ^ j),
        if hm : m < 2 ^ j then (whtMatrix j i ⟨m, hm⟩) * X m ω else 0
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  · change (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ Y k ω) i =
      ∑ m ∈ Finset.range (2 ^ j),
        if hm : m < 2 ^ j then (whtMatrix j i ⟨m, hm⟩) * Y m ω else 0
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp

private lemma sq_integral_mul_le_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  set A := ∫ ω, f ω ^ 2 ∂P
  set B := ∫ ω, f ω * g ω ∂P
  set C := ∫ ω, g ω ^ 2 ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hf0 : (fun ω ↦ f ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp hA0.symm
    have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[P] 0 := by
      filter_upwards [hf0] with ω hω
      have hfω : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [hfω]
    have hB0 : B = 0 := by
      dsimp [B]
      rw [integral_congr_ae hfg0]
      simp
    rw [hB0, ← hA0]
    norm_num
  · set t := B / A
    have hquad_nn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * f ω - g ω) ^ 2 =
        (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2 := fun ω ↦ by ring
    have hint1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) P := hf.integrable_sq.const_mul _
    have hint2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul _
    have hint12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) P := hint1.sub hint2
    simp_rw [hexp] at hquad_nn
    rw [integral_add hint12 hg.integrable_sq, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul] at hquad_nn
    change 0 ≤ t ^ 2 * A - 2 * t * B + C at hquad_nn
    have hid : t ^ 2 * A - 2 * t * B + C = C - B ^ 2 / A := by
      dsimp [t]; field_simp [hA_pos.ne']; ring
    rw [hid] at hquad_nn
    exact ((div_le_iff₀ hA_pos).mp (sub_nonneg.mp hquad_nn)).trans_eq (mul_comm C A)

/-- Multivariate Central Limit Theorem for normalized Walsh–Hadamard entries: let
$(X_n, Y_n)_{n \in \mathbb{N}}$ be i.i.d. zero-mean random pairs with finite second moments
($\sigma_x^2 = \mathbb{E}[X_0^2]$, $\sigma_y^2 = \mathbb{E}[Y_0^2]$,
$C_{xy} = \mathbb{E}[X_0 Y_0]$). Then for any sequence of row indices `row : ℕ → ℕ` with
`row j < 2 ^ j`, `whtPair X Y j ⟨row j, hrow j⟩` converges in distribution as $j \to \infty$ to the
bivariate Gaussian $\mathcal{N}(0, \Sigma)$ with covariance $\Sigma = \begin{pmatrix} \sigma_x^2 &
C_{xy} \\ C_{xy} & \sigma_y^2 \end{pmatrix}$. -/
theorem tendstoInDistribution_whtPair {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (hident : ∀ n, IdentDistrib (fun ω ↦ (WithLp.toLp 2 ![X n ω, Y n ω] : EuclideanSpace ℝ (Fin 2)))
      (fun ω ↦ (WithLp.toLp 2 ![X 0 ω, Y 0 ω] : EuclideanSpace ℝ (Fin 2))) P P)
    (hindep : iIndepFun (fun n ω ↦ (WithLp.toLp 2 ![X n ω, Y n ω] : EuclideanSpace ℝ (Fin 2))) P)
    (hX_lp : MemLp (X 0) 2 P) (hY_lp : MemLp (Y 0) 2 P)
    (hX_mean : ∫ ω, X 0 ω ∂P = 0) (hY_mean : ∫ ω, Y 0 ω ∂P = 0)
    {row : ℕ → ℕ} (hrow : ∀ j, row j < 2 ^ j)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0
      (whtCovMatrix (∫ ω, X 0 ω ^ 2 ∂P) (∫ ω, Y 0 ω ^ 2 ∂P) (∫ ω, X 0 ω * Y 0 ω ∂P))) P') :
    TendstoInDistribution (fun j ω ↦ whtPair X Y j ⟨row j, hrow j⟩ ω) atTop Z (fun _ ↦ P) P' := by
  let Z₀ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ WithLp.toLp 2 ![X n ω, Y n ω]
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    whtCovMatrix (∫ ω, X 0 ω ^ 2 ∂P) (∫ ω, Y 0 ω ^ 2 ∂P) (∫ ω, X 0 ω * Y 0 ω ∂P)
  have hZ₀_meas : ∀ n, Measurable (Z₀ n) := fun n ↦ by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun a ↦ ?_)
    fin_cases a <;> simp [hX_meas n, hY_meas n]
  have hZ₀_lp0 : MemLp (Z₀ 0) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm (hZ₀_meas 0).aestronglyMeasurable]
    have hnorm : (fun ω ↦ ‖Z₀ 0 ω‖ ^ 2) = fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2 := by
      ext ω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Z₀, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact hX_lp.integrable_sq.add hY_lp.integrable_sq
  have hZ₀_lp : ∀ n, MemLp (Z₀ n) 2 P := fun n ↦
    (hident n).memLp_iff.mpr hZ₀_lp0
  have hZ₀_mean0 : ∫ ω, Z₀ 0 ω ∂P = 0 := by
    ext a
    have hproj : (∫ ω, Z₀ 0 ω ∂P) a = ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) a) (Z₀ 0 ω) ∂P := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm
        (hZ₀_lp0.integrable one_le_two)).symm
    rw [hproj]
    fin_cases a <;> simp [Z₀, hX_mean, hY_mean]
  have hZ₀_mean : ∀ n, ∫ ω, Z₀ n ω ∂P = 0 := fun n ↦ by
    rw [(hident n).integral_eq, hZ₀_mean0]
  have hS_pos : S.PosSemidef := by
    refine posSemidef_whtCovMatrix (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _) ?_
    have hcs := sq_integral_mul_le_mul_integral_sq hX_lp hY_lp
    linarith
  let W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun j m ω ↦
    if hm : m < 2 ^ j then
      (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω
    else 0
  have hW_lp : ∀ j, ∀ m < 2 ^ j, MemLp (W j m) 2 P := fun j m hm ↦ by
    have heq : W j m = fun ω ↦ (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω := by
      ext ω; simp [W, hm]
    rw [heq]
    exact (hZ₀_lp m).const_smul (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩)
  have hW_indep : ∀ j, iIndepFun ((Finset.range (2 ^ j)).restrict (W j)) P := fun j ↦ by
    have hsub : iIndepFun (fun idx : Finset.range (2 ^ j) ↦ Z₀ idx.1) P :=
      iIndepFun.precomp Subtype.val_injective hindep
    refine hsub.comp
      (fun idx z ↦ if hm : idx.1 < 2 ^ j then (whtMatrix j ⟨row j, hrow j⟩ ⟨idx.1, hm⟩) • z else 0)
      (fun idx ↦ ?_)
    split_ifs <;> fun_prop
  have hW_mean : ∀ j, ∀ m < 2 ^ j, ∫ ω, W j m ω ∂P = 0 := fun j m hm ↦ by
    have heq : W j m = fun ω ↦ (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω := by
      ext ω; simp [W, hm]
    rw [heq, integral_smul, hZ₀_mean m, smul_zero]
  have hW_lind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j : ℕ ↦ ∑ m ∈ Finset.range (2 ^ j),
        ∫ ω in {ω | ε < ‖W j m ω‖}, ‖W j m ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    intro ε hε
    have hterm_eq : ∀ j : ℕ, ∀ m ∈ Finset.range (2 ^ j),
        ∫ ω in {ω | ε < ‖W j m ω‖}, ‖W j m ω‖ ^ 2 ∂P =
          ((2 ^ j : ℕ) : ℝ)⁻¹ *
            ∫ ω in {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω‖}, ‖Z₀ 0 ω‖ ^ 2 ∂P := by
      intro j m hm_mem
      have hm : m < 2 ^ j := Finset.mem_range.mp hm_mem
      have hpos : (0 : ℝ) < (2 ^ j : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos j)
      have hsqrt_pos : 0 < √((2 ^ j : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
      have habs_h : |Matrix.sylvesterMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩| = 1 := by
        rcases Matrix.sylvesterMatrix_entry_eq_one_or_neg_one j ⟨row j, hrow j⟩ ⟨m, hm⟩ with
          h1 | h1 <;> simp [h1]
      have habs_w : |whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩| = (√((2 ^ j : ℕ) : ℝ))⁻¹ := by
        rw [whtMatrix_apply, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), habs_h, mul_one]
      have hsq_w : (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) ^ 2 = ((2 ^ j : ℕ) : ℝ)⁻¹ := by
        rw [whtMatrix_apply, mul_pow, Matrix.sylvesterMatrix_sq_entry, mul_one, sq, ← mul_inv,
          Real.mul_self_sqrt hpos.le]
      have hset : {ω | ε < ‖W j m ω‖} = {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ m ω‖} := by
        ext ω
        simp only [Set.mem_ofPred_eq, W, hm, ↓reduceDIte, norm_smul, Real.norm_eq_abs, habs_w]
        rw [inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
      have hfn : (fun ω ↦ ‖W j m ω‖ ^ 2) = fun ω ↦ ((2 ^ j : ℕ) : ℝ)⁻¹ * ‖Z₀ m ω‖ ^ 2 := by
        ext ω
        simp only [W, hm, ↓reduceDIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsq_w]
      rw [hset, hfn, integral_const_mul]
      congr 1
      let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
        ({z : EuclideanSpace ℝ (Fin 2) | ε * √((2 ^ j : ℕ) : ℝ) < ‖z‖}).indicator
          (fun z ↦ ‖z‖ ^ 2)
      have hg_meas : Measurable g :=
        (continuous_norm.pow 2).measurable.indicator
          (measurableSet_lt measurable_const continuous_norm.measurable)
      have h0 : ∫ ω in {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ m ω‖}, ‖Z₀ m ω‖ ^ 2 ∂P =
          ∫ ω, g (Z₀ m ω) ∂P :=
        (integral_indicator
          (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hZ₀_meas m)))).symm
      have h1 : ∫ ω in {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω‖}, ‖Z₀ 0 ω‖ ^ 2 ∂P =
          ∫ ω, g (Z₀ 0 ω) ∂P :=
        (integral_indicator
          (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hZ₀_meas 0)))).symm
      rw [h0, h1]
      exact ((hident m).comp hg_meas).integral_eq
    have hsum_eq : (fun j : ℕ ↦ ∑ m ∈ Finset.range (2 ^ j),
        ∫ ω in {ω | ε < ‖W j m ω‖}, ‖W j m ω‖ ^ 2 ∂P) =
        fun j : ℕ ↦ ∫ ω in {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω‖}, ‖Z₀ 0 ω‖ ^ 2 ∂P := by
      ext j
      rw [Finset.sum_congr rfl (hterm_eq j), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc]
      have hne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos two_pos j)).ne'
      rw [mul_inv_cancel₀ hne, one_mul]
    rw [hsum_eq]
    let F : ℕ → Ω → ℝ := fun j ω ↦
      ({ω' | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω'‖}).indicator (fun ω' ↦ ‖Z₀ 0 ω'‖ ^ 2) ω
    have hF_eq : (fun j : ℕ ↦ ∫ ω in {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω‖}, ‖Z₀ 0 ω‖ ^ 2 ∂P) =
        fun j : ℕ ↦ ∫ ω, F j ω ∂P := by
      ext j
      have hset_meas : MeasurableSet {ω | ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω‖} :=
        measurableSet_lt measurable_const (continuous_norm.measurable.comp (hZ₀_meas 0))
      rw [← integral_indicator hset_meas]
    rw [hF_eq]
    have hbound_int : Integrable (fun ω ↦ ‖Z₀ 0 ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hZ₀_meas 0).aestronglyMeasurable).mp hZ₀_lp0
    have hF_meas : ∀ j, AEStronglyMeasurable (F j) P := fun j ↦
      (hbound_int.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hZ₀_meas 0))))
    have hF_le : ∀ j, ∀ᵐ ω ∂P, ‖F j ω‖ ≤ ‖Z₀ 0 ω‖ ^ 2 := fun j ↦
      ae_of_all _ fun ω ↦ by
        dsimp only [F]
        by_cases hmem : ε * √((2 ^ j : ℕ) : ℝ) < ‖Z₀ 0 ω‖
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact sq_nonneg _
    have hthresh : Tendsto (fun j : ℕ ↦ ε * √((2 ^ j : ℕ) : ℝ)) atTop atTop := by
      have hpow_top : Tendsto (fun j : ℕ ↦ ((2 ^ j : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      exact Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp hpow_top)
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ ↦ F j ω) atTop (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hthresh.eventually_gt_atTop ‖Z₀ 0 ω‖] with j hj
        dsimp only [F]
        rw [Set.indicator_of_notMem (not_lt.mpr hj.le)]
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z₀ 0 ω‖ ^ 2)
      hF_meas hbound_int hF_le hF_lim
  have hW_cov : ∀ a b : Fin 2,
      Tendsto (fun j : ℕ ↦ ∑ m ∈ Finset.range (2 ^ j), ∫ ω, W j m ω a * W j m ω b ∂P)
        atTop (𝓝 (S a b)) := by
    intro a b
    refine tendsto_const_nhds.congr fun j ↦ ?_
    have hterm : ∀ m ∈ Finset.range (2 ^ j),
        ∫ ω, W j m ω a * W j m ω b ∂P = ((2 ^ j : ℕ) : ℝ)⁻¹ * S a b := by
      intro m hm_mem
      have hm : m < 2 ^ j := Finset.mem_range.mp hm_mem
      have hpos : (0 : ℝ) < (2 ^ j : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos j)
      have hsq_w : (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) ^ 2 = ((2 ^ j : ℕ) : ℝ)⁻¹ := by
        rw [whtMatrix_apply, mul_pow, Matrix.sylvesterMatrix_sq_entry, mul_one, sq, ← mul_inv,
          Real.mul_self_sqrt hpos.le]
      have hpt : (fun ω ↦ W j m ω a * W j m ω b) =
          fun ω ↦ ((2 ^ j : ℕ) : ℝ)⁻¹ * (Z₀ m ω a * Z₀ m ω b) := by
        ext ω
        simp only [W, hm, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
        calc
          whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩ * Z₀ m ω a *
              (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩ * Z₀ m ω b)
              = (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) ^ 2 * (Z₀ m ω a * Z₀ m ω b) := by ring
          _ = ((2 ^ j : ℕ) : ℝ)⁻¹ * (Z₀ m ω a * Z₀ m ω b) := by rw [hsq_w]
      rw [hpt, integral_const_mul]
      congr 1
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z a * z b
      have hg_meas : Measurable g :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.mul
          (EuclideanSpace.proj (𝕜 := ℝ) b).continuous).measurable
      have hid := ((hident m).comp hg_meas).integral_eq
      change ∫ ω, g (Z₀ m ω) ∂P = ∫ ω, g (Z₀ 0 ω) ∂P at hid
      change ∫ ω, g (Z₀ m ω) ∂P = S a b
      rw [hid]
      fin_cases a <;> fin_cases b <;> simp [g, Z₀, S, mul_comm, sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc]
    have hne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos two_pos j)).ne'
    rw [mul_inv_cancel₀ hne, one_mul]
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    hS_pos hW_lp hW_indep hW_mean hW_lind hW_cov hZ
  refine hclt.congr' (fun j ↦ ?_) (Eventually.of_forall fun j ↦ ae_of_all _ fun ω ↦ ?_)
    EventuallyEq.rfl
  · refine ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun a ↦ ?_)).aemeasurable
    fin_cases a
    · change Measurable fun ω ↦ (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ X k ω) ⟨row j, hrow j⟩
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hX_meas k)
    · change Measurable fun ω ↦ (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ Y k ω) ⟨row j, hrow j⟩
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hY_meas k)
  · exact (whtPair_eq_sum X Y j ⟨row j, hrow j⟩ ω).symm

private lemma abs_sub_clamp_le_sq_div {u M : ℝ} (hM : 0 < M) :
    |u - max (-M) (min M u)| ≤ u ^ 2 / M := by
  rcases le_total u M with huM | huM
  · rcases le_total (-M) u with hMu | hMu
    · rw [min_eq_right huM, max_eq_right hMu, sub_self, abs_zero]
      positivity
    · rw [min_eq_right huM, max_eq_left hMu, abs_of_nonpos (by linarith)]
      have hneg : M ≤ -u := by linarith
      have hsq : (-u) * M ≤ (-u) * (-u) := mul_le_mul_of_nonneg_left hneg (by linarith)
      rw [le_div_iff₀ hM]
      nlinarith
  · rw [min_eq_left huM, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    have hsq : u * M ≤ u * u := mul_le_mul_of_nonneg_left huM (by linarith)
    rw [le_div_iff₀ hM]
    nlinarith

private lemma abs_pwlCorrelator_le_any (L : ℕ) (w α : Fin L → ℝ) (x y : ℝ) :
    |pwlCorrelator L w α x y| ≤ 2 * (∑ l : Fin L, |w l|) * (|x| + |y|) := by
  rw [pwlCorrelator_def, pwlBasis_def, pwlBasis_def, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum : |∑ l : Fin L, (w l * (|x + y - α l| + |x + y + α l|) -
      w l * (|x - y - α l| + |x - y + α l|))| ≤
      ∑ l : Fin L, |w l| * (4 * (|x| + |y|)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |(|x + y - α l|) - (|x - y - α l|)| ≤ 2 * |y| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
        rw [show (x + y - α l) - (x - y - α l) = 2 * y by ring, abs_mul, abs_of_pos two_pos])
    have h2 : |(|x + y + α l|) - (|x - y + α l|)| ≤ 2 * |y| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
        rw [show (x + y + α l) - (x - y + α l) = 2 * y by ring, abs_mul, abs_of_pos two_pos])
    calc |(|x + y - α l| + |x + y + α l|) - (|x - y - α l| + |x - y + α l|)|
        = |(|x + y - α l| - |x - y - α l|) + (|x + y + α l| - |x - y + α l|)| := by
          congr 1; ring
      _ ≤ |(|x + y - α l|) - (|x - y - α l|)| + |(|x + y + α l|) - (|x - y + α l|)| :=
          abs_add_le _ _
      _ ≤ 2 * |y| + 2 * |y| := add_le_add h1 h2
      _ ≤ 4 * (|x| + |y|) := by linarith [abs_nonneg x]
  calc (1 / 2) * |∑ l : Fin L, _|
      ≤ (1 / 2) * ∑ l : Fin L, |w l| * (4 * (|x| + |y|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (∑ l : Fin L, |w l|) * (|x| + |y|) := by
        rw [← Finset.sum_mul]
        ring

private lemma tendsto_integral_of_tendstoInDistribution_of_norm_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    {Z_lim : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P' : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure P']
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_lim : AEMeasurable Z_lim P')
    (htend : TendstoInDistribution Z atTop Z_lim (fun _ ↦ P) P')
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hZ_sq : ∀ j, Integrable (fun ω ↦ ‖Z j ω‖ ^ 2) P ∧ ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ B)
    (hLim_sq : Integrable (fun z ↦ ‖Z_lim z‖ ^ 2) P' ∧ ∫ z, ‖Z_lim z‖ ^ 2 ∂P' ≤ B)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (hf_bound : ∀ z, |f z| ≤ C * ‖z‖) :
    Tendsto (fun j : ℕ ↦ ∫ ω, f (Z j ω) ∂P) atTop (𝓝 (∫ z, f (Z_lim z) ∂P')) := by
  have hf_int_Z : ∀ j, Integrable (fun ω ↦ f (Z j ω)) P := fun j ↦ by
    have hnorm1 : Integrable (fun ω ↦ ‖Z j ω‖) P := by
      have hlp : MemLp (Z j) 2 P :=
        (memLp_two_iff_integrable_sq_norm (hZ_meas j).aestronglyMeasurable).mpr (hZ_sq j).1
      exact (hlp.integrable one_le_two).norm
    refine (hnorm1.const_mul C).mono' (hf_cont.measurable.comp (hZ_meas j)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hf_bound (Z j ω)
  have hf_int_lim : Integrable (fun z ↦ f (Z_lim z)) P' := by
    have hnorm1 : Integrable (fun z ↦ ‖Z_lim z‖) P' := by
      have hlp : MemLp Z_lim 2 P' :=
        (memLp_two_iff_integrable_sq_norm hZ_lim.aestronglyMeasurable).mpr hLim_sq.1
      exact (hlp.integrable one_le_two).norm
    refine (hnorm1.const_mul C).mono' (hf_cont.aestronglyMeasurable.comp_aemeasurable hZ_lim)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hf_bound (Z_lim z)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 8 * (C ^ 2 + 1) * (B + 1) / ε
  have hM : 0 < M := by dsimp [M]; positivity
  let fM : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ max (-M) (min M (f z)),
        continuous_const.max (continuous_const.min hf_cont)⟩ (2 * M) fun z y ↦ by
      rw [Real.dist_eq, abs_le]
      simp only [ContinuousMap.coe_mk]
      have hz_lo : -M ≤ max (-M) (min M (f z)) := le_max_left _ _
      have hz_hi : max (-M) (min M (f z)) ≤ M := max_le (by linarith) (min_le_left _ _)
      have hy_lo : -M ≤ max (-M) (min M (f y)) := le_max_left _ _
      have hy_hi : max (-M) (min M (f y)) ≤ M := max_le (by linarith) (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
  have hfM_apply : ∀ z, fM z = max (-M) (min M (f z)) := fun _ ↦ rfl
  have hpt_bound : ∀ z : EuclideanSpace ℝ (Fin 2), |f z - fM z| ≤ (C ^ 2 / M) * ‖z‖ ^ 2 := by
    intro z
    rw [hfM_apply]
    calc
      |f z - max (-M) (min M (f z))|
          ≤ (f z) ^ 2 / M := abs_sub_clamp_le_sq_div hM
      _ ≤ (C * ‖z‖) ^ 2 / M := by
          refine div_le_div_of_nonneg_right ?_ hM.le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound z) 2
      _ = (C ^ 2 / M) * ‖z‖ ^ 2 := by ring
  have hweak := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun j ↦ (hZ_meas j).aemeasurable) hZ_lim).mp htend fM
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hweak (ε / 2) (half_pos hε)
  have h_eps8 : (C ^ 2 / M) * B ≤ ε / 8 := by
    dsimp [M]
    have hnum : C ^ 2 * B ≤ (C ^ 2 + 1) * (B + 1) := by nlinarith [sq_nonneg C]
    have hden : 0 < 8 * (C ^ 2 + 1) * (B + 1) := by positivity
    calc
      C ^ 2 / (8 * (C ^ 2 + 1) * (B + 1) / ε) * B
          = ε * (C ^ 2 * B) / (8 * (C ^ 2 + 1) * (B + 1)) := by
            field_simp [hε.ne', hden.ne']
      _ ≤ ε * ((C ^ 2 + 1) * (B + 1)) / (8 * (C ^ 2 + 1) * (B + 1)) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hε.le) hden.le
      _ = ε / 8 := by
            field_simp [hden.ne']
  refine ⟨N, fun j hj ↦ ?_⟩
  have htrunc_Z : |∫ ω, f (Z j ω) ∂P - ∫ ω, fM (Z j ω) ∂P| ≤ ε / 8 := by
    have hfM_int : Integrable (fun ω ↦ fM (Z j ω)) P :=
      Integrable.of_bound (fM.continuous.measurable.comp (hZ_meas j)).aestronglyMeasurable M
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, hfM_apply, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    rw [← integral_sub (hf_int_Z j) hfM_int]
    calc
      |∫ ω, (f (Z j ω) - fM (Z j ω)) ∂P|
          ≤ ∫ ω, |f (Z j ω) - fM (Z j ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (C ^ 2 / M) * ‖Z j ω‖ ^ 2 ∂P :=
          integral_mono ((hf_int_Z j).sub hfM_int).norm ((hZ_sq j).1.const_mul _)
            (fun ω ↦ hpt_bound (Z j ω))
      _ = (C ^ 2 / M) * ∫ ω, ‖Z j ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (C ^ 2 / M) * B := mul_le_mul_of_nonneg_left (hZ_sq j).2 (by positivity)
      _ ≤ ε / 8 := h_eps8
  have htrunc_lim : |∫ z, f (Z_lim z) ∂P' - ∫ z, fM (Z_lim z) ∂P'| ≤ ε / 8 := by
    have hfM_int : Integrable (fun z ↦ fM (Z_lim z)) P' :=
      Integrable.of_bound (fM.continuous.aestronglyMeasurable.comp_aemeasurable hZ_lim) M
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, hfM_apply, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    rw [← integral_sub hf_int_lim hfM_int]
    calc
      |∫ z, (f (Z_lim z) - fM (Z_lim z)) ∂P'|
          ≤ ∫ z, |f (Z_lim z) - fM (Z_lim z)| ∂P' := abs_integral_le_integral_abs
      _ ≤ ∫ z, (C ^ 2 / M) * ‖Z_lim z‖ ^ 2 ∂P' :=
          integral_mono (hf_int_lim.sub hfM_int).norm (hLim_sq.1.const_mul _)
            (fun z ↦ hpt_bound (Z_lim z))
      _ = (C ^ 2 / M) * ∫ z, ‖Z_lim z‖ ^ 2 ∂P' := integral_const_mul _ _
      _ ≤ (C ^ 2 / M) * B := mul_le_mul_of_nonneg_left hLim_sq.2 (by positivity)
      _ ≤ ε / 8 := h_eps8
  have hmid : |∫ ω, fM (Z j ω) ∂P - ∫ z, fM (Z_lim z) ∂P'| < ε / 2 := by
    simpa [Real.dist_eq] using hN j hj
  rw [Real.dist_eq]
  have htri : |∫ ω, f (Z j ω) ∂P - ∫ z, f (Z_lim z) ∂P'| ≤
      |∫ ω, f (Z j ω) ∂P - ∫ ω, fM (Z j ω) ∂P| +
        |∫ ω, fM (Z j ω) ∂P - ∫ z, fM (Z_lim z) ∂P'| +
        |∫ z, fM (Z_lim z) ∂P' - ∫ z, f (Z_lim z) ∂P'| := by
    have h1 := abs_add_le (∫ ω, f (Z j ω) ∂P - ∫ ω, fM (Z j ω) ∂P)
      (∫ ω, fM (Z j ω) ∂P - ∫ z, fM (Z_lim z) ∂P')
    have h2 := abs_add_le ((∫ ω, f (Z j ω) ∂P - ∫ ω, fM (Z j ω) ∂P) +
      (∫ ω, fM (Z j ω) ∂P - ∫ z, fM (Z_lim z) ∂P'))
      (∫ z, fM (Z_lim z) ∂P' - ∫ z, f (Z_lim z) ∂P')
    have heq : (∫ ω, f (Z j ω) ∂P - ∫ ω, fM (Z j ω) ∂P) +
        (∫ ω, fM (Z j ω) ∂P - ∫ z, fM (Z_lim z) ∂P') +
        (∫ z, fM (Z_lim z) ∂P' - ∫ z, f (Z_lim z) ∂P') =
        ∫ ω, f (Z j ω) ∂P - ∫ z, f (Z_lim z) ∂P' := by ring
    rw [heq] at h2
    linarith
  rw [abs_sub_comm (∫ z, fM (Z_lim z) ∂P')] at htri
  linarith

private lemma integral_mulVec_whtMatrix_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU_lp : ∀ n, MemLp (U n) 2 P)
    (hU_ident : ∀ n, IdentDistrib (U n) (U 0) P P)
    (hU_indep : iIndepFun U P)
    (hU_mean : ∫ ω, U 0 ω ∂P = 0) (hU_sq : ∫ ω, U 0 ω ^ 2 ∂P = 1)
    (j : ℕ) (i : Fin (2 ^ j)) :
    ∫ ω, ((whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ U k ω) i) ^ 2 ∂P = 1 := by
  have hind_fin : iIndepFun (fun k : Fin (2 ^ j) ↦ (whtMatrix j i k) • U k) P := by
    have h1 : iIndepFun (fun k : Fin (2 ^ j) ↦ U k.1) P :=
      iIndepFun.precomp Fin.val_injective hU_indep
    exact h1.comp (fun k u ↦ (whtMatrix j i k) * u) (fun _ ↦ by fun_prop)
  have hlp_fin : ∀ k : Fin (2 ^ j), MemLp ((whtMatrix j i k) • U k) 2 P := fun k ↦
    (hU_lp k).const_smul (whtMatrix j i k)
  have hvar_sum := ProbabilityTheory.IndepFun.variance_sum (s := Finset.univ)
    (fun k _ ↦ hlp_fin k) (fun a _ b _ hab ↦ hind_fin.indepFun hab)
  have hsum_eq : (∑ k : Fin (2 ^ j), (whtMatrix j i k) • U k) =
      fun ω ↦ (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ U k ω) i := by
    ext ω
    simp [Matrix.mulVec, dotProduct]
  have hmean_sum : ∫ ω, (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ U k ω) i ∂P = 0 := by
    refine integral_mulVec_eq_zero (whtMatrix j) (fun k ↦ (hU_lp k).integrable one_le_two)
      (fun k ↦ ?_) i
    rw [(hU_ident k).integral_eq, hU_mean]
  have hlp_mv : MemLp (fun ω ↦ (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ U k ω) i) 2 P := by
    rw [← hsum_eq]
    exact memLp_finsetSum' (μ := P) _ fun k _ ↦ hlp_fin k
  have hv_lhs := variance_eq_integral hlp_mv.aemeasurable
  rw [hmean_sum] at hv_lhs
  simp only [sub_zero] at hv_lhs
  rw [← hv_lhs, ← hsum_eq, hvar_sum]
  have hpos : (0 : ℝ) < (2 ^ j : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos j)
  have hterm_v : ∀ k : Fin (2 ^ j),
      variance ((whtMatrix j i k) • U k) P = ((2 ^ j : ℕ) : ℝ)⁻¹ := fun k ↦ by
    have hmul_eq : ((whtMatrix j i k) • U k) = fun ω ↦ (whtMatrix j i k) * U k ω := rfl
    rw [hmul_eq, variance_const_mul, variance_eq_integral (hU_lp k).aemeasurable,
      (hU_ident k).integral_eq, hU_mean]
    simp only [sub_zero]
    have hsq_id : ∫ ω, U k ω ^ 2 ∂P = 1 := by
      have hid := ((hU_ident k).comp (continuous_pow 2).measurable).integral_eq
      change ∫ ω, U k ω ^ 2 ∂P = ∫ ω, U 0 ω ^ 2 ∂P at hid
      rw [hid, hU_sq]
    rw [hsq_id, mul_one, whtMatrix_apply, mul_pow, Matrix.sylvesterMatrix_sq_entry, mul_one,
      sq, ← mul_inv, Real.mul_self_sqrt hpos.le]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_v k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

private lemma measurable_whtPair {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (j : ℕ) (i : Fin (2 ^ j)) :
    Measurable (whtPair X Y j i) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun a ↦ ?_)
  fin_cases a
  · change Measurable fun ω ↦ (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ X k ω) i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hX_meas k)
  · change Measurable fun ω ↦ (whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ Y k ω) i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hY_meas k)

private lemma integrable_sq_norm_whtPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (hident : ∀ n, IdentDistrib (fun ω ↦ (WithLp.toLp 2 ![X n ω, Y n ω] : EuclideanSpace ℝ (Fin 2)))
      (fun ω ↦ (WithLp.toLp 2 ![X 0 ω, Y 0 ω] : EuclideanSpace ℝ (Fin 2))) P P)
    (hindep : iIndepFun (fun n ω ↦ (WithLp.toLp 2 ![X n ω, Y n ω] : EuclideanSpace ℝ (Fin 2))) P)
    (hX_lp : MemLp (X 0) 2 P) (hY_lp : MemLp (Y 0) 2 P)
    (hX_mean : ∫ ω, X 0 ω ∂P = 0) (hY_mean : ∫ ω, Y 0 ω ∂P = 0)
    (hX_sq : ∫ ω, X 0 ω ^ 2 ∂P = 1) (hY_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1)
    {row : ℕ → ℕ} (hrow : ∀ j, row j < 2 ^ j) (j : ℕ) :
    Integrable (fun ω ↦ ‖whtPair X Y j ⟨row j, hrow j⟩ ω‖ ^ 2) P ∧
      ∫ ω, ‖whtPair X Y j ⟨row j, hrow j⟩ ω‖ ^ 2 ∂P ≤ 2 := by
  let Z₀ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ WithLp.toLp 2 ![X n ω, Y n ω]
  have hZ₀_meas : ∀ n, Measurable (Z₀ n) := fun n ↦ by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun a ↦ ?_)
    fin_cases a <;> simp [hX_meas n, hY_meas n]
  have hZ₀_lp0 : MemLp (Z₀ 0) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm (hZ₀_meas 0).aestronglyMeasurable]
    have hnorm : (fun ω ↦ ‖Z₀ 0 ω‖ ^ 2) = fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2 := by
      ext ω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Z₀, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact hX_lp.integrable_sq.add hY_lp.integrable_sq
  have hZ₀_lp : ∀ n, MemLp (Z₀ n) 2 P := fun n ↦ (hident n).memLp_iff.mpr hZ₀_lp0
  have hZ_meas : Measurable (whtPair X Y j ⟨row j, hrow j⟩) :=
    measurable_whtPair hX_meas hY_meas j ⟨row j, hrow j⟩
  have hlp_sum : MemLp (whtPair X Y j ⟨row j, hrow j⟩) 2 P := by
    have heq : whtPair X Y j ⟨row j, hrow j⟩ =
        fun ω ↦ ∑ m ∈ Finset.range (2 ^ j),
          if hm : m < 2 ^ j then (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω else 0 :=
      funext fun ω ↦ whtPair_eq_sum X Y j ⟨row j, hrow j⟩ ω
    have hsum_fn :
        (fun ω ↦ ∑ m ∈ Finset.range (2 ^ j),
          if hm : m < 2 ^ j then (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω else 0) =
        ∑ m ∈ Finset.range (2 ^ j), fun ω ↦
          if hm : m < 2 ^ j then (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω else 0 := by
      ext ω; simp
    rw [heq, hsum_fn]
    refine memLp_finsetSum' (ε' := EuclideanSpace ℝ (Fin 2)) (Finset.range (2 ^ j)) fun m hm ↦ ?_
    have hm' : m < 2 ^ j := Finset.mem_range.mp hm
    have hterm : (fun ω ↦ if hm : m < 2 ^ j then
        (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm⟩) • Z₀ m ω else 0) =
        fun ω ↦ (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm'⟩) • Z₀ m ω := by
      ext ω; simp [hm']
    rw [hterm]
    exact (hZ₀_lp m).const_smul (whtMatrix j ⟨row j, hrow j⟩ ⟨m, hm'⟩)
  refine ⟨(memLp_two_iff_integrable_sq_norm hZ_meas.aestronglyMeasurable).mp hlp_sum, ?_⟩
  have hcoord0 : MemLp (fun ω ↦ whtPair X Y j ⟨row j, hrow j⟩ ω 0) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hlp_sum
  have hcoord1 : MemLp (fun ω ↦ whtPair X Y j ⟨row j, hrow j⟩ ω 1) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hlp_sum
  have hnorm_eq : (fun ω ↦ ‖whtPair X Y j ⟨row j, hrow j⟩ ω‖ ^ 2) =
      fun ω ↦ whtPair X Y j ⟨row j, hrow j⟩ ω 0 ^ 2 + whtPair X Y j ⟨row j, hrow j⟩ ω 1 ^ 2 := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, integral_add hcoord0.integrable_sq hcoord1.integrable_sq]
  have hX_all_lp : ∀ n, MemLp (X n) 2 P := fun n ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' (hZ₀_lp n)
  have hY_all_lp : ∀ n, MemLp (Y n) 2 P := fun n ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' (hZ₀_lp n)
  have hX_ident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
    (hident n).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦
    (hident n).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ z ↦ z 0)
      (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ z ↦ z 1)
      (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  change (∫ ω, ((whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ X k ω) ⟨row j, hrow j⟩) ^ 2 ∂P) +
      (∫ ω, ((whtMatrix j).mulVec (fun k : Fin (2 ^ j) ↦ Y k ω) ⟨row j, hrow j⟩) ^ 2 ∂P) ≤ 2
  rw [integral_mulVec_whtMatrix_sq_eq_one hX_all_lp hX_ident hX_indep hX_mean hX_sq j
      ⟨row j, hrow j⟩,
    integral_mulVec_whtMatrix_sq_eq_one hY_all_lp hY_ident hY_indep hY_mean hY_sq j
      ⟨row j, hrow j⟩]
  norm_num

private lemma integrable_sq_norm_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) (bivariateNormalLaw R) ∧
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 ∂(bivariateNormalLaw R) ≤ 2 := by
  have hlp_id : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (bivariateNormalLaw R) := by
    rw [bivariateNormalLaw_def]
    exact IsGaussian.memLp_two_id
  refine ⟨(memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hlp_id, ?_⟩
  have hm0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 (bivariateNormalLaw R) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hlp_id
  have hm1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 (bivariateNormalLaw R) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hlp_id
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) =
      fun z ↦ z 0 ^ 2 + z 1 ^ 2 := by
    ext z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hv0 := variance_coord_zero_bivariateNormalLaw hR
  rw [variance_eq_integral hm0.aemeasurable, integral_coord_zero_bivariateNormalLaw R] at hv0
  simp only [sub_zero] at hv0
  have hv1 := variance_coord_one_bivariateNormalLaw hR
  rw [variance_eq_integral hm1.aemeasurable, integral_coord_one_bivariateNormalLaw R] at hv1
  simp only [sub_zero] at hv1
  rw [hnorm_eq, integral_add hm0.integrable_sq hm1.integrable_sq, hv0, hv1]
  norm_num

private lemma continuous_pwlCorrelator_euclidean (L : ℕ) (w α : Fin L → ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ pwlCorrelator L w α (z 0) (z 1)) := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  simp_rw [pwlCorrelator_def, pwlBasis_def]
  fun_prop

private lemma abs_pwlCorrelator_euclidean_le (L : ℕ) (w α : Fin L → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    |pwlCorrelator L w α (z 0) (z 1)| ≤ (4 * ∑ l : Fin L, |w l|) * ‖z‖ := by
  have h1 := abs_pwlCorrelator_le_any L w α (z 0) (z 1)
  have h0_le : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z (0 : Fin 2)
  have h1_le : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z (1 : Fin 2)
  have hsum_w : 0 ≤ ∑ l : Fin L, |w l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

/-- Asymptotic invariance of expected piecewise-linear correlators under the normalized
Walsh–Hadamard transform: for i.i.d. zero-mean unit-variance random pairs $(X_n, Y_n)$ with
Pearson correlation $R \in [-1, 1]$ and any piecewise-linear mixture correlator with
$\alpha_l \ge 0$, the expected output sequence of WHT entries $(x'_{j, i_j}, y'_{j, i_j})$
converges as $j \to \infty$ to the Gaussian expected output `pwlExpectedOutput L w α R`:
$$\lim_{j \to \infty} \mathbb{E}[f(x'_{j, i_j}, y'_{j, i_j})] = g(R).$$ -/
theorem tendsto_integral_pwlCorrelator_whtPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hY_meas : ∀ n, Measurable (Y n))
    (hident : ∀ n, IdentDistrib
      (fun ω ↦ (WithLp.toLp 2 ![X n ω, Y n ω] : EuclideanSpace ℝ (Fin 2)))
      (fun ω ↦ (WithLp.toLp 2 ![X 0 ω, Y 0 ω] : EuclideanSpace ℝ (Fin 2))) P P)
    (hindep : iIndepFun
      (fun n ω ↦ (WithLp.toLp 2 ![X n ω, Y n ω] : EuclideanSpace ℝ (Fin 2))) P)
    (hX_lp : MemLp (X 0) 2 P) (hY_lp : MemLp (Y 0) 2 P)
    (hX_mean : ∫ ω, X 0 ω ∂P = 0) (hY_mean : ∫ ω, Y 0 ω ∂P = 0)
    (hX_var : variance (X 0) P = 1) (hY_var : variance (Y 0) P = 1)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) (hcorr : pearsonCorr (X 0) (Y 0) P = R)
    {row : ℕ → ℕ} (hrow : ∀ j, row j < 2 ^ j)
    {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l) :
    Tendsto
      (fun j : ℕ ↦
        ∫ ω, pwlCorrelator L w α
          (whtPair X Y j ⟨row j, hrow j⟩ ω 0)
          (whtPair X Y j ⟨row j, hrow j⟩ ω 1) ∂P)
      atTop (𝓝 (pwlExpectedOutput L w α R)) := by
  have hX_sq : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    have hv := variance_eq_integral hX_lp.aemeasurable
    rw [hX_mean, hX_var] at hv
    simpa using hv.symm
  have hY_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
    have hv := variance_eq_integral hY_lp.aemeasurable
    rw [hY_mean, hY_var] at hv
    simpa using hv.symm
  have hXY : ∫ ω, X 0 ω * Y 0 ω ∂P = R := by
    rw [← pearsonCorr_eq_integral_mul_of_zero_mean_unit_var hX_lp hY_lp
      hX_mean hY_mean hX_var hY_var, hcorr]
  have hcov_eq : whtCovMatrix (∫ ω, X 0 ω ^ 2 ∂P) (∫ ω, Y 0 ω ^ 2 ∂P) (∫ ω, X 0 ω * Y 0 ω ∂P) =
      corrMatrix R := by
    rw [hX_sq, hY_sq, hXY]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [whtCovMatrix_apply, corrMatrix_apply]
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0
        (whtCovMatrix (∫ ω, X 0 ω ^ 2 ∂P) (∫ ω, Y 0 ω ^ 2 ∂P) (∫ ω, X 0 ω * Y 0 ω ∂P)))
      (bivariateNormalLaw R) := by
    rw [hcov_eq, ← bivariateNormalLaw_def]
    exact HasLaw.id
  have htend := tendstoInDistribution_whtPair hX_meas hY_meas hident hindep
    hX_lp hY_lp hX_mean hY_mean hrow hZ
  have hlim_val :
      ∫ z : EuclideanSpace ℝ (Fin 2), pwlCorrelator L w α (id z 0) (id z 1)
        ∂(bivariateNormalLaw R) = pwlExpectedOutput L w α R :=
    integral_pwlCorrelator_eq hα hR
  rw [← hlim_val]
  exact tendsto_integral_of_tendstoInDistribution_of_norm_bound
    (Z := fun j ↦ whtPair X Y j ⟨row j, hrow j⟩) (Z_lim := id)
    (fun j ↦ measurable_whtPair hX_meas hY_meas j ⟨row j, hrow j⟩)
    aemeasurable_id htend (by norm_num)
    (integrable_sq_norm_whtPair hX_meas hY_meas hident hindep hX_lp hY_lp
      hX_mean hY_mean hX_sq hY_sq hrow)
    (integrable_sq_norm_bivariateNormalLaw hR)
    (continuous_pwlCorrelator_euclidean L w α)
    (abs_pwlCorrelator_euclidean_le L w α)

end LemmaFourAndPWL

end Papers.arxiv_2304_09242

