module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_10287.MeanCovariance

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Maximum Likelihood Estimation for Truncated Multivariate Normal Distributions

Formalization of Section 4 and Section 7.3 of
Levine, Richards, and Su (`arXiv:2303.10287v3`): sample statistics, log-likelihood functions, score
equations, method-of-moments equivalence and
global MLE optimality via Kullback–Leibler divergence, positive definiteness and the Woodbury
necessary condition for score-equation solutions, and concrete
interior-MLE existence witnesses.

## Main declarations

- `Papers.arxiv_2303_10287.sampleMean`, `Papers.arxiv_2303_10287.sampleScatter`,
  `Papers.arxiv_2303_10287.sampleScatter_decomp`:
  sample mean $\bar{\mathbf{x}}$, sample scatter $\mathbf{S}(\boldsymbol{\alpha})$, and
  algebraic decomposition.
- `Papers.arxiv_2303_10287.truncNormLogLik`,
  `Papers.arxiv_2303_10287.truncNormLogLikPsi`,
  `Papers.arxiv_2303_10287.truncNormLogLik_eq_sum_log_truncNormPDF`:
  log-likelihood $\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ and
  its precision-matrix parameterization $\tilde{\ell}(\boldsymbol{\mu}, \boldsymbol{\Psi})$.
- `Papers.arxiv_2303_10287.prop_score_equations`,
  `Papers.arxiv_2303_10287.prop_score_equations_of_isLocalMaxOn`,
  `Papers.arxiv_2303_10287.method_of_moments_of_score_equations`,
  `Papers.arxiv_2303_10287.prop_score_equations_of_isMaxOn_sum_log_truncNormPDF`,
  `Papers.arxiv_2303_10287.isMaxOn_truncNormLogLik_of_score_equations`,
  `Papers.arxiv_2303_10287.untruncNormConst`,
  `Papers.arxiv_2303_10287.untruncGradNormConst`,
  `Papers.arxiv_2303_10287.untruncHessNormConst`,
  `Papers.arxiv_2303_10287.untruncated_score_specialization`:
  Theorem `\label{thm_score_equations}`, global MLE optimality, and Remark `\label{rem_last}`
  (i)–(ii).
- `Papers.arxiv_2303_10287.sampleScatter_posDef_of_score_equations`,
  `Papers.arxiv_2303_10287.woodbury_quadForm_eq_and_mem_Ico`,
  `Papers.arxiv_2303_10287.score_equations_necessary_condition`,
  `Papers.arxiv_2303_10287.exists_score_equations_solution_d1`,
  `Papers.arxiv_2303_10287.exists_interior_mle_d1`:
  Proposition `\label{prop_necessary_condition}` and concrete non-vacuity witnesses on
  $\mathbb{R}_+^1$.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`,
  Section 4 and Section 7.3):
  - `\label{eq_def_A}`, `\label{eqn:A-hat}`: `sampleScatter`, `sampleScatter_decomp`.
  - `\label{eq_llh_function2}`, `\label{eq_score_funct_Psi}`: `truncNormLogLik`,
    `truncNormLogLikPsi`, `truncNormLogLik_eq_sum_log_truncNormPDF`.
  - `\label{thm_score_equations}`, `\label{rem_last}`: `prop_score_equations`,
    `prop_score_equations_of_isLocalMaxOn`, `prop_score_equations_of_isMaxOn_sum_log_truncNormPDF`,
    `method_of_moments_of_score_equations`, `isMaxOn_truncNormLogLik_of_score_equations`,
    `untruncated_score_specialization`.
  - `\label{prop_necessary_condition}`: `sampleScatter_posDef_of_score_equations`,
    `woodbury_quadForm_eq_and_mem_Ico`, `score_equations_necessary_condition`.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

/-! ### Local Linear Algebra and Domination Helpers -/

private lemma inner_toEuclideanLin_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [inner_toEuclideanLin_sum, inner_toEuclideanLin_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← hA.apply i j]; ring

private lemma exists_pos_quadForm_lower_bound {d : ℕ} {Psi : Matrix (Fin d) (Fin d) ℝ}
    (hPsi : Psi.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : EuclideanSpace ℝ (Fin d), c * ‖w‖ ^ 2 ≤ ⟪w, Psi.toEuclideanLin w⟫ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, fun w ↦ by simp [Subsingleton.elim w 0]⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact ⟨hPsi.isHermitian.minEigenvalue, hPsi.minEigenvalue_pos, fun w ↦ by
      simpa using hPsi.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner w⟩

private lemma continuous_gaussKernel {d : ℕ} (PsiMat : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫)) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).inner
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))))

private lemma integrable_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma toEuclideanLin_inv_mul_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v := by
  ext; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]

private lemma toEuclideanLin_mul_inv_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := by
  ext; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]

/-! ### Sample Statistics and Score Equations -/

/-- Sample mean $\bar{\mathbf{x}} = n^{-1} \sum_{j=1}^n \mathbf{x}_j$
(`truncated_multivariate_normal_TEST_v6.tex:468`). -/
noncomputable def sampleMean {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, x j

theorem sampleMean_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMean x = ((n : ℝ)⁻¹) • ∑ j : Fin n, x j := by rw [sampleMean]

/-- Sample scatter matrix $\mathbf{S}(\boldsymbol{\alpha})$. -/
noncomputable def sampleScatter {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, outerProd (x j - α) (x j - α)

theorem sampleScatter_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) :
    sampleScatter x α = ((n : ℝ)⁻¹) • ∑ j : Fin n, outerProd (x j - α) (x j - α) := by
  rw [sampleScatter]

theorem sampleScatter_isSymm {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) :
    (sampleScatter x α).IsSymm := by
  ext; simp only [Matrix.transpose_apply, sampleScatter_def, Matrix.smul_apply, Matrix.sum_apply,
    outerProd_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Algebraic decomposition $\mathbf{S}(\boldsymbol{\alpha}) =
\mathbf{S}(\bar{\mathbf{x}}) + (\bar{\mathbf{x}} - \boldsymbol{\alpha})
(\bar{\mathbf{x}} - \boldsymbol{\alpha})'$. -/
theorem sampleScatter_decomp {d n : ℕ} (hn : 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin d)) :
    sampleScatter x α =
      sampleScatter x (sampleMean x) +
        outerProd (sampleMean x - α) (sampleMean x - α) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_zero : ∀ i : Fin d, ∑ j : Fin n, (x j - sampleMean x) i = 0 := fun i ↦ by
    simp only [PiLp.sub_apply, sampleMean_def, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]; ring
  ext i j
  simp only [sampleScatter_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    outerProd_apply, smul_eq_mul, show ∀ k : Fin n, (x k - α) i * (x k - α) j =
      (x k - sampleMean x) i * (x k - sampleMean x) j +
        (x k - sampleMean x) i * (sampleMean x - α) j +
        (sampleMean x - α) i * (x k - sampleMean x) j +
        (sampleMean x - α) i * (sampleMean x - α) j from fun _ ↦ by
      simp only [PiLp.sub_apply]; ring,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_zero i, hsum_zero j,
    zero_mul, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn_ne]

/-- Log-likelihood $\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
noncomputable def truncNormLogLik {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) : ℝ :=
  -(n : ℝ) * Real.log (truncNormNormConst d μ S) -
    (1 / 2 : ℝ) * ∑ j : Fin n,
      ⟪x j - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x j - μ)⟫

theorem truncNormLogLik_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormLogLik x μ S = -(n : ℝ) * Real.log (truncNormNormConst d μ S) - (1 / 2 : ℝ) *
      ∑ j : Fin n, ⟪x j - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x j - μ)⟫ := by
  rw [truncNormLogLik]

/-- For positive-orthant samples $\mathbf{x}_1, \ldots, \mathbf{x}_n \in \mathbb{R}_+^d$,
$\sum_{j=1}^n \log f(\mathbf{x}_j; \boldsymbol{\mu}, \boldsymbol{\Sigma}) =
\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
theorem truncNormLogLik_eq_sum_log_truncNormPDF {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, x j ∈ posOrthant d)
    (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    (∑ j : Fin n, Real.log (truncNormPDF d μ S (x j))) = truncNormLogLik x μ S := by
  have hC_pos : 0 < truncNormNormConst d μ S := truncNormNormConst_pos μ hS
  have hterm : ∀ j : Fin n, Real.log (truncNormPDF d μ S (x j)) =
      -Real.log (truncNormNormConst d μ S) -
        (1 / 2 : ℝ) * ⟪x j - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x j - μ)⟫ :=
    fun j ↦ by
      rw [truncNormPDF_of_mem μ S (hx j),
        Real.log_mul (inv_ne_zero hC_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, truncNormLogLik_def]
  ring

/-- Log-likelihood $\tilde{\ell}(\boldsymbol{\mu}, \boldsymbol{\Psi})$ in precision
coordinates. -/
noncomputable def truncNormLogLikPsi {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (Psi : SymMat d) : ℝ :=
  -(n : ℝ) * Real.log (truncNormNormConstPsi d μ Psi) -
    (1 / 2 : ℝ) * (n : ℝ) *
      Matrix.trace ((Psi : Matrix (Fin d) (Fin d) ℝ) * sampleScatter x μ)

theorem truncNormLogLikPsi_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (Psi : SymMat d) :
    truncNormLogLikPsi x μ Psi = -(n : ℝ) * Real.log (truncNormNormConstPsi d μ Psi) -
      (1 / 2 : ℝ) * (n : ℝ) *
        Matrix.trace ((Psi : Matrix (Fin d) (Fin d) ℝ) * sampleScatter x μ) := by
  rw [truncNormLogLikPsi]

theorem truncNormLogLik_eq_truncNormLogLikPsi {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (S Psi : SymMat d)
    (hPsi : (Psi : Matrix (Fin d) (Fin d) ℝ) = (S : Matrix (Fin d) (Fin d) ℝ)⁻¹) :
    truncNormLogLik x μ S = truncNormLogLikPsi x μ Psi := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [truncNormLogLik_def, truncNormLogLikPsi_def,
    truncNormNormConst_eq_truncNormNormConstPsi μ S Psi hPsi, hPsi]
  congr 1
  let Sinv := (S : Matrix (Fin d) (Fin d) ℝ)⁻¹
  have htr : Matrix.trace (Sinv * sampleScatter x μ) =
      ((n : ℝ)⁻¹) * ∑ k : Fin n, ⟪x k - μ, Sinv.toEuclideanLin (x k - μ)⟫ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sampleScatter_def, Matrix.smul_apply,
      Matrix.sum_apply, outerProd_apply, smul_eq_mul, inner_toEuclideanLin_sum, Finset.mul_sum]
    simp_rw [Finset.sum_comm (f := fun (b : Fin d) (k : Fin n) ↦ _)]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]; field_simp [hn_ne]; ring

/-- Directional derivative of $\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ along
$\boldsymbol{\mu} + s\mathbf{v}$. -/
theorem hasDerivAt_truncNormLogLik_mu {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ v : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    HasDerivAt (fun s : ℝ ↦ truncNormLogLik x (μ + s • v) S)
      (-(n : ℝ) * ⟪v, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin
        (truncNormMean d μ S - sampleMean x)⟫) 0 := by
  let PsiMat : Matrix (Fin d) (Fin d) ℝ := (S : Matrix (Fin d) (Fin d) ℝ)⁻¹
  have hd1 := ((Real.hasDerivAt_log (by simpa using (truncNormNormConst_pos μ hS).ne')).comp 0
    (hasDerivAt_truncNormNormConst_line hS μ v)).const_mul (-(n : ℝ))
  have hd2 := HasDerivAt.sum (u := Finset.univ) fun (j : Fin n) (_ : j ∈ Finset.univ) ↦
    (by
      rw [show (fun s : ℝ ↦ ⟪x j - (μ + s • v), PsiMat.toEuclideanLin (x j - (μ + s • v))⟫) =
          fun s : ℝ ↦ ⟪x j - μ, PsiMat.toEuclideanLin (x j - μ)⟫ -
            s * (2 * ⟪v, PsiMat.toEuclideanLin (x j - μ)⟫) +
            (s * s) * ⟪v, PsiMat.toEuclideanLin v⟫ from funext fun s ↦ by
        rw [show x j - (μ + s • v) = (x j - μ) - s • v by abel, map_sub, map_smul,
          inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right,
          inner_toEuclideanLin_symm (A := PsiMat) hS.inv.1 v (x j - μ)]
        simp only [conj_trivial]; ring]
      exact (((hasDerivAt_const 0 ⟪x j - μ, PsiMat.toEuclideanLin (x j - μ)⟫).sub
        ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ⟪v, PsiMat.toEuclideanLin (x j - μ)⟫))).add
        ((((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).congr_deriv
          (by simp : (1 : ℝ) * 0 + 0 * 1 = 0)).mul_const
            ⟪v, PsiMat.toEuclideanLin v⟫)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦
        ⟪x j - (μ + s • v), PsiMat.toEuclideanLin (x j - (μ + s • v))⟫)
        (-2 * ⟪v, PsiMat.toEuclideanLin (x j - μ)⟫) 0).const_mul (1 / 2 : ℝ)
  have hmean_diff : (truncNormNormConst d μ S)⁻¹ • gradNormConst d μ S =
      PsiMat.toEuclideanLin (truncNormMean d μ S - μ) := by
    rw [truncNormMean_eq μ hS, add_sub_cancel_left, map_smul, toEuclideanLin_inv_mul_self hS]
  have hsum_x : (∑ j : Fin n, ⟪v, PsiMat.toEuclideanLin (x j - μ)⟫) =
      (n : ℝ) * ⟪v, PsiMat.toEuclideanLin (sampleMean x - μ)⟫ := by
    have hvec : (∑ j : Fin n, (x j - μ)) = (n : ℝ) • (sampleMean x - μ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [sampleMean_def, smul_sub, smul_smul, mul_inv_cancel₀ hn_ne, one_smul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
    rw [← inner_sum, ← map_sum, hvec, map_smul, inner_smul_right]
  refine ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [truncNormLogLik_def, Pi.sub_apply, Function.comp_apply,
      Finset.sum_apply, Finset.mul_sum, PsiMat])).congr_deriv ?_
  simp only [zero_smul, add_zero]
  change -(n : ℝ) * ((truncNormNormConst d μ S)⁻¹ * ⟪v, gradNormConst d μ S⟫) -
    ∑ j : Fin n, (1 / 2 : ℝ) * (-2 * ⟪v, PsiMat.toEuclideanLin (x j - μ)⟫) = _
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_x,
    show (truncNormNormConst d μ S)⁻¹ * ⟪v, gradNormConst d μ S⟫ =
      ⟪v, PsiMat.toEuclideanLin (truncNormMean d μ S - μ)⟫ by rw [← hmean_diff, inner_smul_right],
    show PsiMat.toEuclideanLin (truncNormMean d μ S - sampleMean x) =
      PsiMat.toEuclideanLin (truncNormMean d μ S - μ) -
        PsiMat.toEuclideanLin (sampleMean x - μ) by rw [← map_sub]; congr 1; abel,
    inner_sub_right]; ring

private lemma hasDerivAt_truncNormNormConstPsi_dir {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {Psi : SymMat d} (hPsi : (Psi : Matrix (Fin d) (Fin d) ℝ).PosDef) (H : SymMat d) :
    HasDerivAt (fun s : ℝ ↦ truncNormNormConstPsi d μ (Psi + s • H))
      (-(1 / 2 : ℝ) * ∫ w, ⟪w - μ, (H : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - μ)⟫ *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (Psi : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - μ)⟫)
        ∂(orthantLebesgue d)) 0 := by
  let PsiMat := (Psi : Matrix (Fin d) (Fin d) ℝ)
  let HMat := (H : Matrix (Fin d) (Fin d) ℝ)
  let LH := LinearMap.toContinuousLinearMap HMat.toEuclideanLin
  obtain ⟨δ, c₀, M₀, hδ, hc₀, _, hdom⟩ := exists_local_gauss_dominator μ hPsi
  let M_H : ℝ := ∑ a : Fin d, ∑ b : Fin d, |HMat a b|
  have hMH : 0 ≤ M_H := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := δ / (M_H + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦
    Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, (PsiMat + s • HMat).toEuclideanLin (w - μ)⟫)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦
    -(1 / 2 : ℝ) * ⟪w - μ, HMat.toEuclideanLin (w - μ)⟫ * F s w
  let B : ℝ := (1 / 2 : ℝ) * ‖LH‖ * M₀
  have hint0 : Integrable (F 0) (orthantLebesgue d) := by
    dsimp only [F, PsiMat]; simp only [zero_smul, add_zero]
    exact (integrable_poly_mul_gaussKernel μ hPsi (f := fun _ ↦ 1) continuous_const
      (a₂ := 0) (a₁ := 0) (a₀ := 1) fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _)
  have hmeas' : AEStronglyMeasurable (F' 0) (orthantLebesgue d) := by
    dsimp only [F', F, PsiMat]; simp only [zero_smul, add_zero]
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).inner
      ((LinearMap.continuous_of_finiteDimensional _).comp
        (continuous_id.sub continuous_const)))).mul
      (continuous_gaussKernel PsiMat μ)).aestronglyMeasurable
  rw [show (fun s : ℝ ↦ truncNormNormConstPsi d μ (Psi + s • H)) =
      fun s : ℝ ↦ ∫ w, F s w ∂(orthantLebesgue d) from
        funext fun _ ↦ truncNormNormConstPsi_def _ _ _]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds (0 : ℝ) hε)
    (Eventually.of_forall fun s ↦
      (continuous_gaussKernel (PsiMat + s • HMat) μ).aestronglyMeasurable)
    hint0 hmeas'
    (ae_of_all _ fun w s hs ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      rw [Real.norm_eq_abs]
      have hentry : ∀ a b, |(PsiMat + s • HMat) a b - PsiMat a b| < δ := fun a b ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, add_sub_cancel_left, smul_eq_mul, abs_mul]
        have hHab : |HMat a b| ≤ M_H :=
          (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)).trans
            (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin d, |HMat i j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
        calc |s| * |HMat a b| ≤ (δ / (M_H + 1)) * M_H :=
              mul_le_mul hs.le hHab (abs_nonneg _) (div_nonneg hδ.le (by linarith))
          _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      dsimp only [F', F]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _)]
      have hq : |⟪w - μ, HMat.toEuclideanLin (w - μ)⟫| ≤ ‖LH‖ * (‖w‖ + ‖μ‖) ^ 2 := by
        have h1 := (abs_real_inner_le_norm (w - μ) (LH (w - μ))).trans
          (mul_le_mul_of_nonneg_left (LH.le_opNorm (w - μ)) (norm_nonneg _))
        have := mul_self_le_mul_self (norm_nonneg _) (norm_sub_le w μ)
        exact h1.trans (by nlinarith [norm_nonneg LH])
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
        (hdom μ (PsiMat + s • HMat) (by simpa using hδ) hentry w) (Real.exp_nonneg _)
        (by positivity)).trans_eq (by dsimp only [B]; ring))
    (integrable_poly_mul_exp_neg_mul_norm_sq hc₀ B (2 * B * ‖μ‖) (B * ‖μ‖ ^ 2))
    (ae_of_all _ fun w s _ ↦ by
      have heq : ∀ u : ℝ, -(1 / 2 : ℝ) * ⟪w - μ, (PsiMat + u • HMat).toEuclideanLin (w - μ)⟫ =
          -(1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫ +
            u * (-(1 / 2 : ℝ) * ⟪w - μ, HMat.toEuclideanLin (w - μ)⟫) := fun _ ↦ by
        simp only [inner_toEuclideanLin_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlin : HasDerivAt (fun u : ℝ ↦
          -(1 / 2 : ℝ) * ⟪w - μ, (PsiMat + u • HMat).toEuclideanLin (w - μ)⟫)
          (-(1 / 2 : ℝ) * ⟪w - μ, HMat.toEuclideanLin (w - μ)⟫) s := by
        simpa using (((hasDerivAt_id s).mul_const _).const_add _).congr_of_eventuallyEq
          (Eventually.of_forall heq)
      simpa only [F', F, mul_comm (Real.exp _)] using hlin.exp)).2.congr_deriv ?_
  dsimp only [F', F, PsiMat, HMat]
  simp only [zero_smul, add_zero, mul_assoc, integral_const_mul]

/-- Directional derivative of $\tilde{\ell}(\boldsymbol{\mu}, \boldsymbol{\Psi})$ along
$\boldsymbol{\Psi} + s\mathbf{H}$. -/
theorem hasDerivAt_truncNormLogLikPsi_dir {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) {S Psi : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hPsi : (Psi : Matrix (Fin d) (Fin d) ℝ) = (S : Matrix (Fin d) (Fin d) ℝ)⁻¹)
    (H : SymMat d) :
    HasDerivAt (fun s : ℝ ↦ truncNormLogLikPsi x μ (Psi + s • H))
      (((n : ℝ) / 2) * ∑ a : Fin d, ∑ b : Fin d, (H : Matrix (Fin d) (Fin d) ℝ) a b *
        (truncNormCov d μ S a b +
          (truncNormMean d μ S a - μ a) * (truncNormMean d μ S b - μ b) -
          sampleScatter x μ a b)) 0 := by
  have hPsi_pd : (Psi : Matrix (Fin d) (Fin d) ℝ).PosDef := by rw [hPsi]; exact hS.inv
  have hd_C := ((Real.hasDerivAt_log
    (by simpa using (truncNormNormConstPsi_pos μ hPsi_pd).ne')).comp 0
      (hasDerivAt_truncNormNormConstPsi_dir μ hPsi_pd H)).const_mul (-(n : ℝ))
  have hd_tr : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (n : ℝ) *
      Matrix.trace (((Psi + s • H : SymMat d) : Matrix (Fin d) (Fin d) ℝ) * sampleScatter x μ))
      ((1 / 2 : ℝ) * (n : ℝ) *
        Matrix.trace ((H : Matrix (Fin d) (Fin d) ℝ) * sampleScatter x μ)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const ((1 / 2 : ℝ) * (n : ℝ) *
      Matrix.trace ((H : Matrix (Fin d) (Fin d) ℝ) * sampleScatter x μ))).const_add
        ((1 / 2 : ℝ) * (n : ℝ) *
          Matrix.trace ((Psi : Matrix (Fin d) (Fin d) ℝ) *
            sampleScatter x μ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp [Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]; ring)).congr_deriv (by simp)
  let HMat : Matrix (Fin d) (Fin d) ℝ := H
  have hC_int : (truncNormNormConstPsi d μ Psi)⁻¹ *
      ∫ w, ⟪w - μ, HMat.toEuclideanLin (w - μ)⟫ *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (Psi : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - μ)⟫)
        ∂(orthantLebesgue d) =
      ∑ a : Fin d, ∑ b : Fin d, HMat a b *
        (truncNormCov d μ S a b +
          (truncNormMean d μ S a - μ a) * (truncNormMean d μ S b - μ b)) := by
    rw [← truncNormNormConst_eq_truncNormNormConstPsi μ S Psi hPsi, hPsi]
    simp_rw [inner_toEuclideanLin_sum HMat]
    rw [← integral_const_mul]
    have hint_ab := fun a b ↦ (integrable_sub_coord_mul_gaussKernel μ μ hS.inv a b).const_mul
      (HMat a b * (truncNormNormConst d μ S)⁻¹)
    rw [show (fun w ↦ (truncNormNormConst d μ S)⁻¹ *
          ((∑ a : Fin d, ∑ b : Fin d, HMat a b * (w - μ) a * (w - μ) b) *
            Real.exp (-(1 / 2 : ℝ) *
              ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫))) =
          fun w ↦ ∑ a : Fin d, ∑ b : Fin d, (HMat a b * (truncNormNormConst d μ S)⁻¹) *
            ((w a - μ a) * (w b - μ b) * Real.exp (-(1 / 2 : ℝ) *
              ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) from
        funext fun _ ↦ by
          simp only [Finset.sum_mul, Finset.mul_sum, PiLp.sub_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finset_sum_mem Finset.univ fun a _ ↦
        integrable_finset_sum_mem Finset.univ fun b _ ↦ hint_ab a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finset_sum_mem Finset.univ fun b _ ↦ hint_ab a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, mul_assoc]; congr 1
    rw [← integral_const_mul,
      show (∫ w, (truncNormNormConst d μ S)⁻¹ * ((w a - μ a) * (w b - μ b) *
            Real.exp (-(1 / 2 : ℝ) *
              ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫))
          ∂(orthantLebesgue d)) =
          ∫ w, (w a - μ a) * (w b - μ b) * truncNormPDF d μ S w by
        rw [orthantLebesgue_def, ← integral_indicator (measurableSet_posOrthant d)]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          by_cases hw : w ∈ posOrthant d <;> simp [hw]; ring),
      integral_sub_coord_mul_truncNormPDF μ hS μ a b]
  have htr_sum : Matrix.trace (HMat * sampleScatter x μ) =
      ∑ a : Fin d, ∑ b : Fin d, HMat a b * sampleScatter x μ a b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [← (sampleScatter_isSymm x μ).apply a b]
  refine ((hd_C.sub hd_tr).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (truncNormLogLikPsi_def x μ (Psi + s • H)).symm)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  change -(n : ℝ) * ((truncNormNormConstPsi d μ Psi)⁻¹ *
      (-(1 / 2 : ℝ) * ∫ w, ⟪w - μ, HMat.toEuclideanLin (w - μ)⟫ *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪w - μ, (Psi : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - μ)⟫)
        ∂(orthantLebesgue d))) -
    (1 / 2 : ℝ) * (n : ℝ) * Matrix.trace (HMat * sampleScatter x μ) = _
  rw [show ∀ a b : ℝ, -(n : ℝ) * (a * (-(1 / 2 : ℝ) * b)) = ((n : ℝ) / 2) * (a * b) from
      fun _ _ ↦ by ring, hC_int, htr_sum, show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Score equations (`\label{thm_score_equations}`: `\label{eq_score_eqs_nu}` and
`\label{eq_score_eqs_Lambda}`) at an interior stationary point $(\widehat{\boldsymbol{\mu}},
\widehat{\boldsymbol{\Sigma}})$ of the log-likelihood. -/
theorem prop_score_equations {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hstat_mu : ∀ v : EuclideanSpace ℝ (Fin d),
      deriv (fun s : ℝ ↦ truncNormLogLik x (μ_hat + s • v) S_hat) 0 = 0)
    (hstat_Psi : ∀ H : SymMat d,
      deriv (fun s : ℝ ↦ truncNormLogLikPsi x μ_hat
        (mkSymMat (S_hat : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS.inv.1 + s • H)) 0 = 0) :
    (μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x) ∧
    ((S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnu : truncNormMean d μ_hat S_hat = sampleMean x := by
    let w := (S_hat : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin
      (truncNormMean d μ_hat S_hat - sampleMean x)
    have h0 := (hasDerivAt_truncNormLogLik_mu x μ_hat w hS).deriv.symm.trans (hstat_mu w)
    change -(n : ℝ) * ⟪w, w⟫ = 0 at h0
    have hw0 :=
      inner_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hn_pos.ne'))
    rw [← sub_eq_zero,
      ← toEuclideanLin_mul_inv_self hS (truncNormMean d μ_hat S_hat - sampleMean x)]
    exact (congrArg (S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin hw0).trans (map_zero _)
  have hcov_eq : truncNormCov d μ_hat S_hat = sampleScatter x (sampleMean x) := by
    ext i j
    let Eij : Matrix (Fin d) (Fin d) ℝ := Matrix.single i j 1 + Matrix.single j i 1
    have hEij_symm : Eij.IsSymm := by
      ext a b; simp only [Matrix.transpose_apply, Eij, Matrix.add_apply, Matrix.single,
        Matrix.of_apply]
      by_cases h1 : i = b <;> by_cases h2 : j = a <;>
        by_cases h3 : j = b <;> by_cases h4 : i = a <;> simp [h1, h2, h3, h4, and_comm, add_comm]
    let H : SymMat d := mkSymMat Eij hEij_symm
    have hd0 := (hasDerivAt_truncNormLogLikPsi_dir x μ_hat hS (coe_mkSymMat _ _) H).deriv.symm.trans
      (hstat_Psi H)
    rw [coe_mkSymMat] at hd0
    have hsum0 := (mul_eq_zero.mp hd0).resolve_left (by positivity)
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦
      truncNormCov d μ_hat S_hat a b +
        (truncNormMean d μ_hat S_hat a - μ_hat a) * (truncNormMean d μ_hat S_hat b - μ_hat b) -
        sampleScatter x μ_hat a b
    have hM_symm : M.IsSymm := by
      ext a b; simp only [Matrix.transpose_apply, M, Matrix.of_apply]
      rw [(truncNormCov_isSymm d μ_hat S_hat).apply a b,
        (sampleScatter_isSymm x μ_hat).apply a b]; ring
    have h1 : ∀ r s : Fin d,
        ∑ a : Fin d, ∑ b : Fin d, (Matrix.single r s (1 : ℝ)) a b * M a b = M r s := fun r s ↦ by
      rw [Finset.sum_eq_single r _ (fun hr ↦ False.elim (hr (Finset.mem_univ r))),
        Finset.sum_eq_single s _ (fun hs ↦ False.elim (hs (Finset.mem_univ s)))]
      · simp [Matrix.single]
      · intro b _ hb; simp [Matrix.single, Ne.symm hb]
      · intro a _ ha; simp [Matrix.single, Ne.symm ha]
    have h2M : 2 * M i j = 0 := by
      have heval : ∑ a : Fin d, ∑ b : Fin d, Eij a b * M a b = 2 * M i j := by
        simp only [Eij, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        rw [h1 i j, h1 j i, ← hM_symm.apply i j]; ring
      rw [← heval]; simpa only [M, Matrix.of_apply] using hsum0
    dsimp only [M, Matrix.of_apply] at h2M
    rw [sampleScatter_decomp hn x μ_hat, Matrix.add_apply, outerProd_apply, hnu] at h2M
    simp only [PiLp.sub_apply] at h2M; linarith
  exact ⟨by rw [← truncNormMean_eq μ_hat hS, hnu],
    by rw [← hcov_eq, truncNormCov_eq μ_hat hS, hnu]⟩

/-- Theorem `\label{thm_score_equations}` deduced from interior local maximality of the
log-likelihood $\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
theorem prop_score_equations_of_isLocalMaxOn {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hmax : IsLocalMaxOn (Function.uncurry (truncNormLogLik x))
      (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) (μ_hat, S_hat)) :
    (μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x) ∧
    ((S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) := by
  have hmax_nhds : IsLocalMax (Function.uncurry (truncNormLogLik x)) (μ_hat, S_hat) :=
    hmax.isLocalMax
      ((isOpen_univ.prod Matrix.isOpen_setOfPred_posDef_selfAdjoint).mem_nhds ⟨mem_univ _, hS⟩)
  have hmax' : ∀ᶠ p in 𝓝 (μ_hat, S_hat),
      Function.uncurry (truncNormLogLik x) p ≤
        Function.uncurry (truncNormLogLik x) (μ_hat, S_hat) := hmax_nhds
  refine prop_score_equations hn x μ_hat hS (fun v ↦ ?_) (fun H ↦ ?_)
  · have hcont_mu : ContinuousAt (fun s : ℝ ↦ (μ_hat + s • v, S_hat)) 0 := by
      simpa using ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const).continuousAt (x := 0)
    have ht_mu : Filter.Tendsto (fun s : ℝ ↦ (μ_hat + s • v, S_hat))
        (𝓝 0) (𝓝 (μ_hat, S_hat)) := by simpa using hcont_mu.tendsto
    have hloc_mu : IsLocalMax (fun s : ℝ ↦ truncNormLogLik x (μ_hat + s • v) S_hat) 0 :=
      show ∀ᶠ s in 𝓝 (0 : ℝ),
          truncNormLogLik x (μ_hat + s • v) S_hat ≤
            truncNormLogLik x (μ_hat + (0 : ℝ) • v) S_hat by
        simpa using ht_mu.eventually hmax'
    exact hloc_mu.deriv_eq_zero
  · let Psi_hat : SymMat d := mkSymMat (S_hat : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS.inv.1
    have hPsi_eq : (Psi_hat : Matrix (Fin d) (Fin d) ℝ) = (S_hat : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
      coe_mkSymMat _ _
    have hPsi_pd : (Psi_hat : Matrix (Fin d) (Fin d) ℝ).PosDef := hPsi_eq.symm ▸ hS.inv
    have hadd_cont : Continuous (fun s : ℝ ↦ Psi_hat + s • H) :=
      continuous_induced_rng.mpr (by
        convert (continuous_const.add (continuous_id.smul continuous_const) :
          Continuous fun s : ℝ ↦ (Psi_hat : Matrix (Fin d) (Fin d) ℝ) +
            s • (H : Matrix (Fin d) (Fin d) ℝ)) using 1; ext s; simp)
    have hnhds : ∀ᶠ s : ℝ in 𝓝 0,
        ((Psi_hat + s • H : SymMat d) : Matrix (Fin d) (Fin d) ℝ).PosDef :=
      (hadd_cont.continuousAt (x := 0)).eventually
        (Matrix.isOpen_setOfPred_posDef_selfAdjoint.mem_nhds (by simpa using hPsi_pd))
    let invSym : SymMat d → SymMat d := fun P ↦ mkSymMat
      (P : Matrix (Fin d) (Fin d) ℝ)⁻¹ (symMat_isSymm P).inv
    have hinv_cont : ContinuousAt invSym Psi_hat := by
      refine tendsto_subtype_rng.mpr ?_
      change Filter.Tendsto (fun P : SymMat d ↦ (invSym P : Matrix (Fin d) (Fin d) ℝ))
        (𝓝 Psi_hat) (𝓝 (invSym Psi_hat : Matrix (Fin d) (Fin d) ℝ))
      dsimp only [invSym]; simp_rw [coe_mkSymMat, Matrix.inv_def, Ring.inverse_eq_inv']
      exact (continuous_subtype_val.matrix_det.continuousAt.inv₀ hPsi_pd.det_pos.ne').smul
        continuous_subtype_val.matrix_adjugate.continuousAt
    have hS0 : invSym Psi_hat = S_hat := by
      ext a b; have := hS.isUnit.invertible
      simp [invSym, hPsi_eq, Matrix.inv_inv_of_invertible]
    have hinv0 : ContinuousAt invSym (Psi_hat + (0 : ℝ) • H) := by simpa using hinv_cont
    have hcomp : ContinuousAt (fun s : ℝ ↦ (μ_hat, invSym (Psi_hat + s • H))) 0 :=
      continuousAt_const.prodMk (ContinuousAt.comp (g := invSym)
        (f := fun s : ℝ ↦ Psi_hat + s • H) hinv0 (hadd_cont.continuousAt (x := 0)))
    have ht_S : Filter.Tendsto (fun s : ℝ ↦ (μ_hat, invSym (Psi_hat + s • H)))
        (𝓝 0) (𝓝 (μ_hat, S_hat)) := by
      convert hcomp.tendsto using 2; simp [hS0]
    have hloc_S : IsLocalMax (fun s : ℝ ↦ truncNormLogLik x μ_hat (invSym (Psi_hat + s • H))) 0 :=
      show ∀ᶠ s in 𝓝 (0 : ℝ),
          truncNormLogLik x μ_hat (invSym (Psi_hat + s • H)) ≤
            truncNormLogLik x μ_hat (invSym (Psi_hat + (0 : ℝ) • H)) by
        simpa [zero_smul, add_zero, hS0] using ht_S.eventually hmax'
    have hev : (fun s : ℝ ↦ truncNormLogLikPsi x μ_hat (Psi_hat + s • H)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ truncNormLogLik x μ_hat (invSym (Psi_hat + s • H)) :=
      hnhds.mono fun s hs ↦ (truncNormLogLik_eq_truncNormLogLikPsi hn x μ_hat
        (invSym (Psi_hat + s • H)) (Psi_hat + s • H) (by
          have := hs.isUnit.invertible; simp [invSym, Matrix.inv_inv_of_invertible])).symm
    exact (hloc_S.congr hev.symm).deriv_eq_zero

/-- Remark `\label{rem_last}` (ii) (`truncated_multivariate_normal_TEST_v6.tex:595`): any solution
$(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}})$ of the score equations equates the
truncated-normal mean and
covariance to the sample mean $\bar{\mathbf{x}}$ and centered sample scatter
$\mathbf{S}(\bar{\mathbf{x}})$, matching the method-of-moments estimator of
$(\boldsymbol{\nu}, \boldsymbol{\Lambda})$. -/
theorem method_of_moments_of_score_equations {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hscore1 : μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x)
    (hscore2 : (S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) :
    truncNormMean d μ_hat S_hat = sampleMean x ∧
      truncNormCov d μ_hat S_hat = sampleScatter x (sampleMean x) := by
  have hnu : truncNormMean d μ_hat S_hat = sampleMean x := by
    rw [truncNormMean_eq μ_hat hS, hscore1]
  exact ⟨hnu, by rw [truncNormCov_eq μ_hat hS, hnu, hscore2]⟩

private lemma integrable_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    Integrable (truncNormPDF d μ S) volume := by
  rw [truncNormPDF_def, integrable_indicator_iff (measurableSet_posOrthant d)]
  change Integrable _ (volume.restrict (posOrthant d)); rw [← orthantLebesgue_def]
  exact ((integrable_poly_mul_gaussKernel μ hS.inv (f := fun _ ↦ 1) continuous_const
    (a₂ := 0) (a₁ := 0) (a₀ := 1) fun _ ↦ by norm_num).congr
    (ae_of_all _ fun _ ↦ one_mul _)).const_mul _

/-- Global MLE optimality of score-equation solutions: any
$(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}})$ with
$\widehat{\boldsymbol{\Sigma}} > 0$ solving the score equations globally maximizes the
log-likelihood
$\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ over $\mathbb{R}^d \times \mathcal{S}_{++}^d$
(via Gibbs' inequality / nonnegativity of Kullback–Leibler divergence). -/
theorem isMaxOn_truncNormLogLik_of_score_equations {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hscore1 : μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x)
    (hscore2 : (S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) :
    IsMaxOn (Function.uncurry (truncNormLogLik x))
      (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) (μ_hat, S_hat) := by
  have hmom := method_of_moments_of_score_equations x μ_hat hS hscore1 hscore2
  let p_hat : EuclideanSpace ℝ (Fin d) → ℝ := truncNormPDF d μ_hat S_hat
  let logDens : EuclideanSpace ℝ (Fin d) → SymMat d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun μ' S' w ↦ -Real.log (truncNormNormConst d μ' S') -
      (1 / 2 : ℝ) * ⟪w - μ', (S' : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ')⟫
  have heval : ∀ (μ' : EuclideanSpace ℝ (Fin d)) {S' : SymMat d},
      (S' : Matrix (Fin d) (Fin d) ℝ).PosDef →
      Integrable (fun w ↦ logDens μ' S' w * p_hat w) volume ∧
        (n : ℝ) * ∫ w, logDens μ' S' w * p_hat w = truncNormLogLik x μ' S' := by
    intro μ' S' hS''
    let Sinv : Matrix (Fin d) (Fin d) ℝ := (S' : Matrix (Fin d) (Fin d) ℝ)⁻¹
    have hint_ab : ∀ a b : Fin d,
        Integrable (fun w ↦ (w a - μ' a) * (w b - μ' b) * p_hat w) volume := fun a b ↦ by
      rw [show (fun w ↦ (w a - μ' a) * (w b - μ' b) * p_hat w) =
          (posOrthant d).indicator (fun w ↦ (truncNormNormConst d μ_hat S_hat)⁻¹ *
            ((w a - μ' a) * (w b - μ' b) * Real.exp (-(1 / 2 : ℝ) *
              ⟪w - μ_hat, (S_hat : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ_hat)⟫))) from
          funext fun w ↦ by
            by_cases hw : w ∈ posOrthant d
            · simp only [p_hat, truncNormPDF_of_mem _ _ hw, indicator_of_mem hw]; ring
            · simp [p_hat, hw],
        integrable_indicator_iff (measurableSet_posOrthant d)]
      change Integrable _ (volume.restrict (posOrthant d)); rw [← orthantLebesgue_def]
      exact (integrable_sub_coord_mul_gaussKernel μ_hat μ' hS.inv a b).const_mul _
    have hexpand : (fun w ↦ logDens μ' S' w * p_hat w) =
        fun w ↦ (-Real.log (truncNormNormConst d μ' S')) * p_hat w -
          (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
            Sinv a b * ((w a - μ' a) * (w b - μ' b) * p_hat w) := funext fun w ↦ by
      dsimp only [logDens]
      rw [inner_toEuclideanLin_sum Sinv, sub_mul]
      congr 1
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [PiLp.sub_apply]; ring
    have hint1 : Integrable (fun w ↦ (-Real.log (truncNormNormConst d μ' S')) * p_hat w) volume :=
      (integrable_truncNormPDF μ_hat hS).const_mul _
    have hint2 : Integrable (fun w ↦ (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        Sinv a b * ((w a - μ' a) * (w b - μ' b) * p_hat w)) volume :=
      (integrable_finset_sum_mem Finset.univ fun a _ ↦
        integrable_finset_sum_mem Finset.univ fun b _ ↦ (hint_ab a b).const_mul _).const_mul _
    refine ⟨hexpand ▸ hint1.sub hint2, ?_⟩
    have hsum_int :
        (∫ w, ∑ a : Fin d, ∑ b : Fin d, Sinv a b * ((w a - μ' a) * (w b - μ' b) * p_hat w)) =
          ∑ a : Fin d, ∫ w, ∑ b : Fin d, Sinv a b * ((w a - μ' a) * (w b - μ' b) * p_hat w) :=
      integral_finset_sum_mem Finset.univ fun a _ ↦
        integrable_finset_sum_mem Finset.univ fun b _ ↦ (hint_ab a b).const_mul _
    have hsum : (∑ a : Fin d, ∫ w, ∑ b : Fin d,
          Sinv a b * ((w a - μ' a) * (w b - μ' b) * p_hat w)) =
        Matrix.trace (Sinv * sampleScatter x μ') := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum_mem Finset.univ fun b _ ↦ (hint_ab a b).const_mul _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, integral_sub_coord_mul_truncNormPDF μ_hat hS μ' a b,
        hmom.1, hmom.2, (sampleScatter_isSymm x μ').apply a b,
        sampleScatter_decomp hn x μ', Matrix.add_apply, outerProd_apply]
      simp only [PiLp.sub_apply]
    rw [hexpand, integral_sub hint1 hint2, integral_const_mul, integral_truncNormPDF μ_hat hS,
      mul_one, integral_const_mul, hsum_int, hsum]
    let Psi' : SymMat d := mkSymMat Sinv hS''.inv.1
    rw [truncNormLogLik_eq_truncNormLogLikPsi hn x μ' S' Psi' (coe_mkSymMat _ _),
      truncNormLogLikPsi_def,
      ← truncNormNormConst_eq_truncNormNormConstPsi μ' S' Psi' (coe_mkSymMat _ _),
      show (Psi' : Matrix (Fin d) (Fin d) ℝ) = Sinv from coe_mkSymMat _ _]
    ring
  rintro ⟨μ, S⟩ ⟨_, hS'⟩
  dsimp only at hS'
  change truncNormLogLik x μ S ≤ truncNormLogLik x μ_hat S_hat
  obtain ⟨hl, heq⟩ := heval μ hS'
  obtain ⟨hl_hat, heq_hat⟩ := heval μ_hat hS
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
      logDens μ S w * p_hat w - logDens μ_hat S_hat w * p_hat w ≤
        truncNormPDF d μ S w - p_hat w := fun w ↦ by
    by_cases hw : w ∈ posOrthant d
    · have hC1 : 0 < truncNormNormConst d μ S := truncNormNormConst_pos μ hS'
      have hC2 : 0 < truncNormNormConst d μ_hat S_hat := truncNormNormConst_pos μ_hat hS
      have hp : 0 < truncNormPDF d μ S w := by
        rw [truncNormPDF_of_mem _ _ hw]; exact mul_pos (inv_pos.mpr hC1) (Real.exp_pos _)
      have hq : 0 < p_hat w := by
        dsimp only [p_hat]; rw [truncNormPDF_of_mem _ _ hw]
        exact mul_pos (inv_pos.mpr hC2) (Real.exp_pos _)
      have hlogp : Real.log (truncNormPDF d μ S w) = logDens μ S w := by
        rw [truncNormPDF_of_mem _ _ hw, Real.log_mul (inv_ne_zero hC1.ne') (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]; dsimp only [logDens]; ring
      have hlogq : Real.log (p_hat w) = logDens μ_hat S_hat w := by
        dsimp only [p_hat]
        rw [truncNormPDF_of_mem _ _ hw, Real.log_mul (inv_ne_zero hC2.ne') (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]; dsimp only [logDens]; ring
      have hgibbs : Real.log (truncNormPDF d μ S w / p_hat w) ≤
          truncNormPDF d μ S w / p_hat w - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp hq)
      have hmul := mul_le_mul_of_nonneg_right hgibbs hq.le
      rw [Real.log_div hp.ne' hq.ne', hlogp, hlogq,
        show (logDens μ S w - logDens μ_hat S_hat w) * p_hat w =
          logDens μ S w * p_hat w - logDens μ_hat S_hat w * p_hat w by ring,
        show (truncNormPDF d μ S w / p_hat w - 1) * p_hat w =
          truncNormPDF d μ S w - p_hat w by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']] at hmul
      exact hmul
    · simp [p_hat, hw]
  have hint_le := integral_mono (hl.sub hl_hat)
    ((integrable_truncNormPDF μ hS').sub (integrable_truncNormPDF μ_hat hS)) hpt
  simp only [Pi.sub_apply] at hint_le
  rw [integral_sub hl hl_hat,
    integral_sub (integrable_truncNormPDF μ hS') (integrable_truncNormPDF μ_hat hS),
    integral_truncNormPDF μ hS', integral_truncNormPDF μ_hat hS, sub_self] at hint_le
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdiff : (n : ℝ) * (∫ w, logDens μ S w * p_hat w) ≤
      (n : ℝ) * (∫ w, logDens μ_hat S_hat w * p_hat w) :=
    mul_le_mul_of_nonneg_left (sub_nonpos.mp hint_le) hn_nonneg
  rwa [heq, heq_hat] at hdiff

/-- Faithful global-MLE formulation of Theorem `\label{thm_score_equations}` and Remark
`\label{rem_last}` (ii): if $(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}})$ with
$\widehat{\boldsymbol{\Sigma}} > 0$ globally maximizes
$\sum_{j=1}^n \log f(\mathbf{x}_j; \boldsymbol{\mu}, \boldsymbol{\Sigma})$ for positive-orthant
samples $\mathbf{x}_1, \ldots, \mathbf{x}_n \in \mathbb{R}_+^d$, then it satisfies both score
equations and the method-of-moments
identities $\boldsymbol{\nu}(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}}) =
\bar{\mathbf{x}}$ and
$\boldsymbol{\Lambda}(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}}) =
\mathbf{S}(\bar{\mathbf{x}})$. -/
theorem prop_score_equations_of_isMaxOn_sum_log_truncNormPDF {d n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, x j ∈ posOrthant d)
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hmax : IsMaxOn (fun p : EuclideanSpace ℝ (Fin d) × SymMat d ↦
        ∑ j : Fin n, Real.log (truncNormPDF d p.1 p.2 (x j)))
      (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) (μ_hat, S_hat)) :
    (μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x) ∧
    ((S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) ∧
    truncNormMean d μ_hat S_hat = sampleMean x ∧
    truncNormCov d μ_hat S_hat = sampleScatter x (sampleMean x) := by
  have hmax_ll : IsMaxOn (Function.uncurry (truncNormLogLik x))
      (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) (μ_hat, S_hat) := by
    rintro ⟨μ, S⟩ ⟨_, hS'⟩
    dsimp only at hS'
    change truncNormLogLik x μ S ≤ truncNormLogLik x μ_hat S_hat
    rw [← truncNormLogLik_eq_sum_log_truncNormPDF hx μ hS',
      ← truncNormLogLik_eq_sum_log_truncNormPDF hx μ_hat hS]
    exact hmax (show (μ, S) ∈ _ from ⟨mem_univ _, hS'⟩)
  have hscores := prop_score_equations_of_isLocalMaxOn hn x μ_hat hS hmax_ll.isLocalMaxOn
  have hmom := method_of_moments_of_score_equations x μ_hat hS hscores.1 hscores.2
  exact ⟨hscores.1, hscores.2, hmom.1, hmom.2⟩

/-- Untruncated Gaussian normalizing constant
$\int_{\mathbb{R}^d} \exp(-\frac{1}{2}(\mathbf{w} - \boldsymbol{\mu})'\boldsymbol{\Sigma}^{-1}
(\mathbf{w} - \boldsymbol{\mu}))\,d\mathbf{w}$. -/
noncomputable def untruncNormConst (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) : ℝ :=
  ∫ w, Real.exp (-(1 / 2 : ℝ) *
    ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)

theorem untruncNormConst_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    untruncNormConst d μ S = ∫ w, Real.exp (-(1 / 2 : ℝ) *
      ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫) := by
  rw [untruncNormConst]

/-- For $\boldsymbol{\Sigma} > 0$, `untruncNormConst d μ S` is independent of $\boldsymbol{\mu}$. -/
theorem untruncNormConst_eq (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    untruncNormConst d μ S =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (S : Matrix (Fin d) (Fin d) ℝ).det ^ (-(1 : ℝ) / 2))⁻¹ := by
  let SMat := (S : Matrix (Fin d) (Fin d) ℝ)
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * SMat.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  have huniv : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ SMat)) univ =
      1 := by
    rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hgauss : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ SMat) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal μ SMat).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr fun x ↦
        Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ SMat x)]
      simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
      rw [huniv]; exact ENNReal.one_lt_top⟩
  have huniv_real :
      ENNReal.ofReal (∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ SMat x) =
        ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hgauss (ae_of_all _ fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ SMat x)]
    simpa only [← TauCeti.Probability.multivariateGaussianPDF_def, ENNReal.ofReal_one] using huniv
  have hint_one : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ SMat x = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ SMat x) zero_le_one).mp huniv_real
  have heq : (fun w ↦ Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, SMat⁻¹.toEuclideanLin (w - μ)⟫)) =
      fun w ↦ c⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal μ SMat w :=
    funext fun w ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      simp only [Fintype.card_fin]
      change _ = c⁻¹ * (c * Real.exp (-⟪w - μ, SMat⁻¹.toEuclideanLin (w - μ)⟫ / 2))
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      congr 1; ring
  rw [untruncNormConst_def, heq, integral_const_mul, hint_one, mul_one]

/-- Gradient of the untruncated normalizing constant with respect to $\boldsymbol{\mu}$. -/
noncomputable def untruncGradNormConst (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    fderiv ℝ (fun m ↦ untruncNormConst d m S) μ (EuclideanSpace.single i 1)

/-- Hessian of the untruncated normalizing constant with respect to $\boldsymbol{\mu}$. -/
noncomputable def untruncHessNormConst (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun m ↦ untruncGradNormConst d m S) μ (EuclideanSpace.single i 1) j

/-- In the untruncated case, $(\nabla C)(\boldsymbol{\mu}, \boldsymbol{\Sigma}) = \mathbf{0}$
(`truncated_multivariate_normal_TEST_v6.tex:593`). -/
theorem untruncGradNormConst_eq_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    untruncGradNormConst d μ S = 0 := by
  ext i
  rw [untruncGradNormConst, WithLp.ofLp_toLp]
  have hconst : (fun m : EuclideanSpace ℝ (Fin d) ↦ untruncNormConst d m S) =
      fun _ ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (S : Matrix (Fin d) (Fin d) ℝ).det ^ (-(1 : ℝ) / 2))⁻¹ :=
    funext fun m ↦ untruncNormConst_eq d m hS
  rw [hconst, (hasFDerivAt_const _ _).fderiv]
  simp

/-- In the untruncated case, $(\nabla\nabla' C)(\boldsymbol{\mu}, \boldsymbol{\Sigma}) =
\mathbf{0}$ (`truncated_multivariate_normal_TEST_v6.tex:593`). -/
theorem untruncHessNormConst_eq_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    untruncHessNormConst d μ S = 0 := by
  ext i j
  have hconst : (fun m : EuclideanSpace ℝ (Fin d) ↦ untruncGradNormConst d m S) = fun _ ↦ 0 :=
    funext fun m ↦ untruncGradNormConst_eq_zero m hS
  rw [untruncHessNormConst, Matrix.of_apply, hconst, (hasFDerivAt_const _ _).fderiv]
  simp

/-- Remark `\label{rem_last}`: in the untruncated case the normalizing constant does not depend on
$\boldsymbol{\mu}$, so its gradient and Hessian vanish and the score equations reduce to
$\widehat{\boldsymbol{\mu}} = \bar{\mathbf{x}}$ and
$\widehat{\boldsymbol{\Sigma}} = \mathbf{S}(\bar{\mathbf{x}})$. -/
theorem untruncated_score_specialization {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hscore1 : μ_hat + (untruncNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
        (untruncGradNormConst d μ_hat S_hat)) = sampleMean x)
    (hscore2 : (S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (untruncNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * untruncHessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) :
    untruncGradNormConst d μ_hat S_hat = 0 ∧
      untruncHessNormConst d μ_hat S_hat = 0 ∧
      μ_hat = sampleMean x ∧
      (S_hat : Matrix (Fin d) (Fin d) ℝ) = sampleScatter x (sampleMean x) := by
  have hgrad := untruncGradNormConst_eq_zero μ_hat hS
  have hhess := untruncHessNormConst_eq_zero μ_hat hS
  have hmu : μ_hat = sampleMean x := by simpa [hgrad] using hscore1
  refine ⟨hgrad, hhess, hmu, ?_⟩
  have h := hscore2; rw [hhess, sub_eq_zero.mpr hmu.symm] at h
  convert h using 1; ext; simp [outerProd_apply]

/-! ### Necessary Condition for Score-Equation Solutions -/

private lemma posDef_add_vecMulVec_self_star {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (u : Fin d → ℝ) :
    (P + Matrix.vecMulVec u (star u)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hP.1.add (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]), fun x hx ↦ ?_⟩
  have hP_pos : 0 < x ⬝ᵥ (P *ᵥ x) := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hx
  have hu_nn : 0 ≤ x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x) := by
    have hsplit : x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x) =
        (∑ i : Fin d, x i * u i) * (∑ j : Fin d, x j * u j) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    exact mul_self_nonneg _
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
  simp only [star_trivial] at hu_nn
  linarith

private lemma inv_add_vecMulVec_self_star {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (u : Fin d → ℝ) :
    (P + Matrix.vecMulVec u (star u))⁻¹ =
      P⁻¹ - (1 + star u ⬝ᵥ (P⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) := by
  let q : ℝ := star u ⬝ᵥ (P⁻¹ *ᵥ u)
  have hq_nn : 0 ≤ q := by
    simpa [q, star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg u
  have h1q : (1 + q : ℝ) ≠ 0 := by linarith
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hP_mul_Pinv_u : P *ᵥ (P⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
  have hmul1 : Matrix.vecMulVec u (star u) * P⁻¹ = Matrix.vecMulVec u (star u ᵥ* P⁻¹) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
      Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul2 : P * Matrix.vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) =
      Matrix.vecMulVec u (star u ᵥ* P⁻¹) := by
    have hmul2' : P * Matrix.vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) =
        Matrix.vecMulVec (P *ᵥ (P⁻¹ *ᵥ u)) (star u ᵥ* P⁻¹) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul2', hP_mul_Pinv_u]
  have hmul3 : Matrix.vecMulVec u (star u) * Matrix.vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) =
      q • Matrix.vecMulVec u (star u ᵥ* P⁻¹) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, q,
      dotProduct, star_trivial]
    rw [show (∑ x : Fin d, u i * u x * ((P⁻¹ *ᵥ u) x * (u ᵥ* P⁻¹) j)) =
        (∑ x : Fin d, u x * (P⁻¹ *ᵥ u) x) * (u i * (u ᵥ* P⁻¹) j) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring]
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, hPPinv, hmul1, hmul2, hmul3]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, q]
  dsimp only [q] at h1q
  field_simp [h1q]
  ring

/-- Woodbury quadratic-form identity (`truncated_multivariate_normal_TEST_v6.tex:1115-1125`):
for $\mathbf{U} > 0$ and $\mathbf{v} \in \mathbb{R}^d$,
$\mathbf{v}'(\mathbf{U} + \mathbf{v}\mathbf{v}')^{-1}\mathbf{v} =
\frac{\mathbf{v}'\mathbf{U}^{-1}\mathbf{v}}{1 + \mathbf{v}'\mathbf{U}^{-1}\mathbf{v}}
\in [0, 1)$. -/
theorem woodbury_quadForm_eq_and_mem_Ico {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (U + outerProd v v)⁻¹.toEuclideanLin v⟫ =
      ⟪v, U⁻¹.toEuclideanLin v⟫ / (1 + ⟪v, U⁻¹.toEuclideanLin v⟫) ∧
    0 ≤ ⟪v, (U + outerProd v v)⁻¹.toEuclideanLin v⟫ ∧
    ⟪v, (U + outerProd v v)⁻¹.toEuclideanLin v⟫ < 1 := by
  let q : ℝ := ⟪v, U⁻¹.toEuclideanLin v⟫
  have hq_nonneg : 0 ≤ q := by
    obtain ⟨c, hc, hb⟩ := exists_pos_quadForm_lower_bound hU.inv
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hb v)
  have h1q_pos : 0 < 1 + q := by linarith
  have hq_entry : (∑ i : Fin d, ∑ j : Fin d, U⁻¹ i j * v i * v j) = q :=
    (inner_toEuclideanLin_sum U⁻¹ v v).symm
  have hdot : star v.ofLp ⬝ᵥ (U⁻¹ *ᵥ v.ofLp) = q := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [← hq_entry]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvec_quad : ⟪v, (Matrix.vecMulVec (U⁻¹ *ᵥ v.ofLp) (star v.ofLp ᵥ* U⁻¹)).toEuclideanLin v⟫ =
      q * q := by
    rw [inner_toEuclideanLin_sum]
    have hmul : (∑ i : Fin d, ∑ j : Fin d,
        Matrix.vecMulVec (U⁻¹ *ᵥ v.ofLp) (star v.ofLp ᵥ* U⁻¹) i j * v i * v j) =
        (∑ i : Fin d, v.ofLp i * (U⁻¹ *ᵥ v.ofLp) i) *
          (∑ j : Fin d, (star v.ofLp ᵥ* U⁻¹) j * v.ofLp j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.vecMulVec_apply]; ring
    have hright : (∑ j : Fin d, (star v.ofLp ᵥ* U⁻¹) j * v.ofLp j) = q := by
      simp only [star_trivial, Matrix.vecMul, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [show (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * U⁻¹ i j * v.ofLp j) =
          ∑ i : Fin d, ∑ j : Fin d, U⁻¹ i j * v i * v j from
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [← hU.inv.1.apply i j]; ring, hq_entry]
    rw [hmul, show (∑ i : Fin d, v.ofLp i * (U⁻¹ *ᵥ v.ofLp) i) = q from hdot, hright]
  have heq : ⟪v, (U + outerProd v v)⁻¹.toEuclideanLin v⟫ = q / (1 + q) := by
    rw [show outerProd v v = Matrix.vecMulVec v.ofLp (star v.ofLp) by
          ext i j; simp [outerProd_apply, Matrix.vecMulVec_apply],
      inv_add_vecMulVec_self_star hU v.ofLp, inner_toEuclideanLin_sum]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    rw [hq_entry,
      show (∑ i : Fin d, ∑ j : Fin d, (1 + star v.ofLp ⬝ᵥ U⁻¹ *ᵥ v.ofLp)⁻¹ *
          Matrix.vecMulVec (U⁻¹ *ᵥ v.ofLp) (star v.ofLp ᵥ* U⁻¹) i j * v i * v j) =
        (1 + star v.ofLp ⬝ᵥ U⁻¹ *ᵥ v.ofLp)⁻¹ *
          ⟪v, (Matrix.vecMulVec (U⁻¹ *ᵥ v.ofLp) (star v.ofLp ᵥ* U⁻¹)).toEuclideanLin v⟫ by
        rw [inner_toEuclideanLin_sum]; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      hdot, hvec_quad]
    field_simp [h1q_pos.ne']; ring
  exact ⟨heq, heq ▸ div_nonneg hq_nonneg h1q_pos.le, by rw [heq, div_lt_one h1q_pos]; linarith⟩

/-- Positive definiteness of both the centered sample scatter $\mathbf{S}(\bar{\mathbf{x}})$ and
the uncentered sample scatter $\widehat{\mathbf{S}} = \mathbf{S}(\widehat{\boldsymbol{\mu}})$ at
any solution $(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}})$ of the score
equations, certifying invertibility of $\widehat{\mathbf{S}}$. -/
theorem sampleScatter_posDef_of_score_equations {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hscore1 : μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x)
    (hscore2 : (S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) :
    (sampleScatter x (sampleMean x)).PosDef ∧ (sampleScatter x μ_hat).PosDef := by
  have hmom := method_of_moments_of_score_equations x μ_hat hS hscore1 hscore2
  have hbar : (sampleScatter x (sampleMean x)).PosDef := by
    rw [← hmom.2]
    exact truncNormCov_posDef μ_hat hS
  refine ⟨hbar, ?_⟩
  rw [sampleScatter_decomp hn x μ_hat,
    show outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      Matrix.vecMulVec (sampleMean x - μ_hat).ofLp (star (sampleMean x - μ_hat).ofLp) by
        ext i j; simp [outerProd_apply, Matrix.vecMulVec_apply]]
  exact posDef_add_vecMulVec_self_star hbar (sampleMean x - μ_hat).ofLp

/-- Necessary condition for the existence of a solution to the score equations
(`\label{prop_necessary_condition}`, `truncated_multivariate_normal_TEST_v6.tex:608-615`):
$0 \le (\bar{\mathbf{x}} - \widehat{\boldsymbol{\mu}})' \widehat{\mathbf{S}}^{-1}
(\bar{\mathbf{x}} - \widehat{\boldsymbol{\mu}}) < 1$, where
$\widehat{\mathbf{S}} = \mathbf{S}(\widehat{\boldsymbol{\mu}})$. -/
theorem score_equations_necessary_condition {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ_hat : EuclideanSpace ℝ (Fin d)) {S_hat : SymMat d}
    (hS : (S_hat : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hscore1 : μ_hat + (truncNormNormConst d μ_hat S_hat)⁻¹ •
      ((S_hat : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (gradNormConst d μ_hat S_hat)) =
      sampleMean x)
    (hscore2 : (S_hat : Matrix (Fin d) (Fin d) ℝ) +
      (truncNormNormConst d μ_hat S_hat)⁻¹ •
        ((S_hat : Matrix (Fin d) (Fin d) ℝ) * hessNormConst d μ_hat S_hat *
          (S_hat : Matrix (Fin d) (Fin d) ℝ)) -
      outerProd (sampleMean x - μ_hat) (sampleMean x - μ_hat) =
      sampleScatter x (sampleMean x)) :
    0 ≤ ⟪sampleMean x - μ_hat,
        (sampleScatter x μ_hat)⁻¹.toEuclideanLin (sampleMean x - μ_hat)⟫ ∧
      ⟪sampleMean x - μ_hat,
        (sampleScatter x μ_hat)⁻¹.toEuclideanLin (sampleMean x - μ_hat)⟫ < 1 := by
  have hnu : truncNormMean d μ_hat S_hat = sampleMean x := by
    rw [truncNormMean_eq μ_hat hS, hscore1]
  have hw := woodbury_quadForm_eq_and_mem_Ico (show (sampleScatter x (sampleMean x)).PosDef by
    rw [show sampleScatter x (sampleMean x) = truncNormCov d μ_hat S_hat by
      rw [truncNormCov_eq μ_hat hS, hnu, hscore2]]
    exact truncNormCov_posDef μ_hat hS) (sampleMean x - μ_hat)
  rw [← sampleScatter_decomp hn x μ_hat] at hw
  exact ⟨hw.2.1, hw.2.2⟩

/-- Non-vacuity witness for `prop_score_equations` and `score_equations_necessary_condition`:
for $d = 1$, $n = 2$, $\widehat{\boldsymbol{\mu}} = \mathbf{0}$, and
$\widehat{\boldsymbol{\Sigma}} = \mathbf{I}_1$, there exists a positive sample
$\mathbf{x}_1, \mathbf{x}_2 \in \mathbb{R}_+^1$ solving the stationary score equations and
satisfying $0 \le (\bar{\mathbf{x}} - \widehat{\boldsymbol{\mu}})' \widehat{\mathbf{S}}^{-1}
(\bar{\mathbf{x}} - \widehat{\boldsymbol{\mu}}) < 1$. -/
theorem exists_score_equations_solution_d1 :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (μ_hat : EuclideanSpace ℝ (Fin 1))
      (S_hat : SymMat 1) (hS : (S_hat : Matrix (Fin 1) (Fin 1) ℝ).PosDef),
      (∀ j, x j ∈ posOrthant 1) ∧
      (∀ v, deriv (fun s : ℝ ↦ truncNormLogLik x (μ_hat + s • v) S_hat) 0 = 0) ∧
      (∀ H, deriv (fun s : ℝ ↦ truncNormLogLikPsi x μ_hat
        (mkSymMat (S_hat : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ hS.inv.1 + s • H)) 0 = 0) ∧
      0 ≤ ⟪sampleMean x - μ_hat,
        (sampleScatter x μ_hat)⁻¹.toEuclideanLin (sampleMean x - μ_hat)⟫ ∧
      ⟪sampleMean x - μ_hat,
        (sampleScatter x μ_hat)⁻¹.toEuclideanLin (sampleMean x - μ_hat)⟫ < 1 := by
  let S_hat : SymMat 1 := mkSymMat 1 Matrix.isSymm_one
  have hS : (S_hat : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [coe_mkSymMat]; exact Matrix.PosDef.one
  let ν₀ : ℝ := truncNormMean 1 0 S_hat 0
  let Λ₀ : ℝ := truncNormCov 1 0 S_hat 0 0
  have hΛ_pos : 0 < Λ₀ := by
    have hpd := truncNormCov_posDef (0 : EuclideanSpace ℝ (Fin 1)) hS
    have h0 := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 (x := fun _ ↦ (1 : ℝ))
      (fun h ↦ by simpa using congrFun h 0)
    simpa [Λ₀, dotProduct, Matrix.mulVec] using h0
  let C : ℝ := truncNormNormConst 1 0 S_hat
  have hC_pos : 0 < C := truncNormNormConst_pos 0 hS
  have h1d_bridge : ∀ g : ℝ → ℝ,
      (∫ w : EuclideanSpace ℝ (Fin 1), g (w 0) * truncNormPDF 1 0 S_hat w) =
        C⁻¹ * ∫ t in Ioi (0 : ℝ), g t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    intro g
    have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)
    have hmp2 := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
    rw [← hmp1.symm.integral_comp', ← hmp2.symm.integral_comp', ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
    let w : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 ((MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ).symm t)
    have hw0 : w 0 = t := rfl
    have hw_mem : w ∈ posOrthant 1 ↔ 0 < t := by
      rw [mem_posOrthant_iff]
      exact ⟨fun h ↦ hw0 ▸ h 0, fun h i ↦ by rw [Subsingleton.elim i 0, hw0]; exact h⟩
    by_cases ht : (0 : ℝ) < t
    · have hw : w ∈ posOrthant 1 := hw_mem.mpr ht
      have hquad : ⟪w - 0, (S_hat : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (w - 0)⟫ =
          t ^ 2 := by
        rw [sub_zero, inner_toEuclideanLin_sum, Fin.sum_univ_one, Fin.sum_univ_one]
        simp [S_hat, hw0, sq]
      change g (w 0) * truncNormPDF 1 0 S_hat w = _
      rw [hw0, truncNormPDF_of_mem _ _ hw, hquad, indicator_of_mem ht]
      dsimp only [C]; ring
    · have hw : w ∉ posOrthant 1 := fun h ↦ ht (hw_mem.mp h)
      change g (w 0) * truncNormPDF 1 0 S_hat w = _
      rw [truncNormPDF_of_notMem _ _ hw, indicator_of_notMem ht]; ring
  have hC_eval : C = Real.sqrt (Real.pi / 2) := by
    have hC1d : C = ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      dsimp only [C]; rw [truncNormNormConst_def, orthantLebesgue_def,
        ← integral_indicator (measurableSet_posOrthant 1)]
      have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)
      have hmp2 := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
      rw [← hmp1.symm.integral_comp', ← hmp2.symm.integral_comp',
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
      let w : EuclideanSpace ℝ (Fin 1) :=
        WithLp.toLp 2 ((MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ).symm t)
      have hw0 : w 0 = t := rfl
      have hw_mem : w ∈ posOrthant 1 ↔ 0 < t := by
        rw [mem_posOrthant_iff]
        exact ⟨fun h ↦ hw0 ▸ h 0, fun h i ↦ by rw [Subsingleton.elim i 0, hw0]; exact h⟩
      by_cases ht : (0 : ℝ) < t
      · have hw : w ∈ posOrthant 1 := hw_mem.mpr ht
        have hquad : ⟪w - 0, (S_hat : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (w - 0)⟫ =
            t ^ 2 := by
          rw [sub_zero, inner_toEuclideanLin_sum, Fin.sum_univ_one, Fin.sum_univ_one]
          simp [S_hat, hw0, sq]
        change (posOrthant 1).indicator _ w = _
        rw [indicator_of_mem hw, indicator_of_mem ht, hquad]
      · have hw : w ∉ posOrthant 1 := fun h ↦ ht (hw_mem.mp h)
        change (posOrthant 1).indicator _ w = _
        rw [indicator_of_notMem hw, indicator_of_notMem ht]
    rw [hC1d]
    have hg : ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
        Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 := by
      simpa [neg_mul] using integral_gaussian_Ioi (1 / 2 : ℝ)
    rw [hg, show Real.pi / (1 / 2 : ℝ) = 2 ^ 2 * (Real.pi / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h1d_exp1 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = 1 := by
    have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Ioi 0) := by
      have h := (integrableOn_Ioi_mul_exp_mul (a := -1 / 2) (by norm_num)).const_mul
        (Real.exp (1 / 2))
      refine h.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-1 / 2 * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1)])
      exact (mul_le_mul_of_nonneg_left hexp ht.le).trans_eq (by ring)
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * x ^ 2))
          (t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)))
      convert (h1.exp).neg using 1; ring
    have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) atTop atBot :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp hlim).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp
  have h1d_exp2 : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = C := by
    have hint_sq :
        IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Ioi 0) := by
      have h := (integrableOn_Ioi_sq_mul_exp_mul (a := -1 / 2) (by norm_num)).const_mul
        (Real.exp (1 / 2))
      refine h.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-1 / 2 * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1)])
      exact (mul_le_mul_of_nonneg_left hexp (sq_nonneg t)).trans_eq (by ring)
    have hint_0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Ioi 0) := by
      have h := (integrableOn_Ioi_exp_mul (a := -1 / 2) (by norm_num)).const_mul
        (Real.exp (1 / 2))
      refine h.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1)])
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
          ((t ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)))
      refine (((hasDerivAt_id t).mul h1.exp).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring)).congr_deriv (by dsimp; ring)
    have htend : Tendsto (fun x : ℝ ↦ -x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.exp (1 / 2) * (x * Real.exp (-1 / 2 * x)))
          atTop (𝓝 0) := by
        have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (b := 1 / 2) (by norm_num)
        have ht' : Tendsto (fun x : ℝ ↦ x * Real.exp (-1 / 2 * x)) atTop (𝓝 0) := by
          refine ht.congr fun x ↦ ?_; rw [Real.rpow_one]; congr 2; ring
        simpa using ht'.const_mul (Real.exp (1 / 2))
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, mul_comm (Real.exp (1 / 2)) x, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])) hx
    have hzero := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((hint_sq.sub hint_0).congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi) htend
    rw [show (fun t : ℝ ↦ (t ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
        fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) - Real.exp (-(1 / 2 : ℝ) * t ^ 2)
      from funext fun _ ↦ by ring, integral_sub hint_sq hint_0] at hzero
    simp only [neg_zero, zero_mul, sub_zero] at hzero
    have hC1d : C = ∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      have h1 := h1d_bridge (fun _ ↦ 1)
      simp only [one_mul, integral_truncNormPDF 0 hS] at h1
      have h2 := congrArg (C * ·) h1
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h2
    linarith
  have hν_eq : ν₀ = C⁻¹ := by
    dsimp only [ν₀]; rw [truncNormMean_apply, h1d_bridge (fun t ↦ t), h1d_exp1, mul_one]
  have hsecond : ∫ w : EuclideanSpace ℝ (Fin 1), (w 0 * w 0) * truncNormPDF 1 0 S_hat w = 1 := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 * w 0 * truncNormPDF 1 0 S_hat w) =
        fun w ↦ (w 0) ^ 2 * truncNormPDF 1 0 S_hat w from funext fun _ ↦ by ring,
      h1d_bridge (fun t ↦ t ^ 2), h1d_exp2, inv_mul_cancel₀ hC_pos.ne']
  have hΛ_eq : Λ₀ = 1 - ν₀ ^ 2 := by
    have hsub := integral_sub_coord_mul_truncNormPDF (0 : EuclideanSpace ℝ (Fin 1)) hS 0 0 0
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at hsub
    change _ = Λ₀ + ν₀ * ν₀ at hsub
    linarith
  have hC_sq_lt : C ^ 2 < 2 := by
    rw [hC_eval, Real.sq_sqrt (by positivity)]; linarith [Real.pi_lt_four]
  have hΛ_lt_νsq : Λ₀ < ν₀ ^ 2 := by
    rw [hΛ_eq, hν_eq]
    have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
    have h1 : 1 < 2 * (C⁻¹) ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hC2_pos]; linarith
    linarith
  have hν_pos : 0 < ν₀ := hν_eq ▸ inv_pos.mpr hC_pos
  have hsqrt_lt : Real.sqrt Λ₀ < ν₀ := by
    rw [← Real.sqrt_sq hν_pos.le]
    exact Real.sqrt_lt_sqrt hΛ_pos.le hΛ_lt_νsq
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
    WithLp.toLp 2 fun _ ↦ if k = 0 then ν₀ - Real.sqrt Λ₀ else ν₀ + Real.sqrt Λ₀
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hx_pos : ∀ j, x j ∈ posOrthant 1 := fun j ↦ mem_posOrthant_iff.mpr fun i ↦ by
    rw [Subsingleton.elim i 0]; dsimp only [x]
    fin_cases j <;> simp <;> linarith [Real.sqrt_nonneg Λ₀, hsqrt_lt]
  have hmean_eq : sampleMean x = truncNormMean 1 0 S_hat := by
    ext i; rw [Subsingleton.elim i 0, sampleMean_def, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two, smul_eq_mul]
    simp only [x, Nat.cast_ofNat, ↓reduceIte, h10, ν₀]
    ring
  have hscat_eq : sampleScatter x (sampleMean x) = truncNormCov 1 0 S_hat := by
    have hx0 : (x 0 - sampleMean x).ofLp 0 = -Real.sqrt Λ₀ := by
      rw [hmean_eq]; simp [x, ν₀]
    have hx1 : (x 1 - sampleMean x).ofLp 0 = Real.sqrt Λ₀ := by
      rw [hmean_eq]; simp [x, h10, ν₀]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, sampleScatter_def,
      Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_two, outerProd_apply, outerProd_apply,
      smul_eq_mul]
    change (2 : ℝ)⁻¹ * ((x 0 - sampleMean x).ofLp 0 * (x 0 - sampleMean x).ofLp 0 +
      (x 1 - sampleMean x).ofLp 0 * (x 1 - sampleMean x).ofLp 0) = truncNormCov 1 0 S_hat 0 0
    rw [hx0, hx1]
    nlinarith [Real.sq_sqrt hΛ_pos.le]
  have hstat_mu : ∀ v, deriv (fun s : ℝ ↦ truncNormLogLik x (0 + s • v) S_hat) 0 = 0 := fun v ↦ by
    rw [(hasDerivAt_truncNormLogLik_mu x 0 v hS).deriv, hmean_eq, sub_self, map_zero,
      inner_zero_right, mul_zero]
  have hstat_Psi : ∀ H, deriv (fun s : ℝ ↦ truncNormLogLikPsi x 0
      (mkSymMat (S_hat : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ hS.inv.1 + s • H)) 0 = 0 := fun H ↦ by
    have hd := hasDerivAt_truncNormLogLikPsi_dir x 0 hS
      (Psi := mkSymMat (S_hat : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ hS.inv.1) (coe_mkSymMat _ _) H
    rw [hd.deriv, sampleScatter_decomp (by norm_num) x 0, hscat_eq, hmean_eq]
    simp
  have hscores := prop_score_equations (by norm_num) x 0 hS hstat_mu hstat_Psi
  have hnec := score_equations_necessary_condition (by norm_num) x 0 hS hscores.1 hscores.2
  exact ⟨x, 0, S_hat, hS, hx_pos, hstat_mu, hstat_Psi, hnec.1, hnec.2⟩

/-- Non-vacuity witness for `prop_score_equations_of_isLocalMaxOn`,
`prop_score_equations_of_isMaxOn_sum_log_truncNormPDF`, and
`sampleScatter_posDef_of_score_equations`: on $\mathbb{R}_+^1$ with $n = 2$, there exists a
positive sample $\mathbf{x}_1, \mathbf{x}_2 \in \mathbb{R}_+^1$ and an interior parameter pair
$(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}})$ with
$\widehat{\boldsymbol{\Sigma}} > 0$ globally maximizing both
$\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ and
$\sum_{j=1}^2 \log f(\mathbf{x}_j; \boldsymbol{\mu}, \boldsymbol{\Sigma})$, with
$\widehat{\mathbf{S}} > 0$ and
$0 \le (\bar{\mathbf{x}} - \widehat{\boldsymbol{\mu}})' \widehat{\mathbf{S}}^{-1}
(\bar{\mathbf{x}} - \widehat{\boldsymbol{\mu}}) < 1$. -/
theorem exists_interior_mle_d1 :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (μ_hat : EuclideanSpace ℝ (Fin 1))
      (S_hat : SymMat 1),
      (S_hat : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (∀ j, x j ∈ posOrthant 1) ∧
      IsMaxOn (Function.uncurry (truncNormLogLik x))
        (Set.univ ×ˢ {S : SymMat 1 | (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef})
        (μ_hat, S_hat) ∧
      IsMaxOn (fun p : EuclideanSpace ℝ (Fin 1) × SymMat 1 ↦
          ∑ j : Fin 2, Real.log (truncNormPDF 1 p.1 p.2 (x j)))
        (Set.univ ×ˢ {S : SymMat 1 | (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef})
        (μ_hat, S_hat) ∧
      (sampleScatter x μ_hat).PosDef ∧
      0 ≤ ⟪sampleMean x - μ_hat,
        (sampleScatter x μ_hat)⁻¹.toEuclideanLin (sampleMean x - μ_hat)⟫ ∧
      ⟪sampleMean x - μ_hat,
        (sampleScatter x μ_hat)⁻¹.toEuclideanLin (sampleMean x - μ_hat)⟫ < 1 := by
  obtain ⟨x, μ_hat, S_hat, hS, hx_pos, hstat_mu, hstat_Psi, hnec1, hnec2⟩ :=
    exists_score_equations_solution_d1
  have hscores := prop_score_equations (by norm_num) x μ_hat hS hstat_mu hstat_Psi
  have hmax_ll := isMaxOn_truncNormLogLik_of_score_equations (by norm_num) x μ_hat hS
    hscores.1 hscores.2
  have hmax_sum : IsMaxOn (fun p : EuclideanSpace ℝ (Fin 1) × SymMat 1 ↦
      ∑ j : Fin 2, Real.log (truncNormPDF 1 p.1 p.2 (x j)))
      (Set.univ ×ˢ {S : SymMat 1 | (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef}) (μ_hat, S_hat) := by
    rintro ⟨μ, S⟩ ⟨_, hS'⟩
    dsimp only at hS'
    change (∑ j : Fin 2, Real.log (truncNormPDF 1 μ S (x j))) ≤
      ∑ j : Fin 2, Real.log (truncNormPDF 1 μ_hat S_hat (x j))
    rw [truncNormLogLik_eq_sum_log_truncNormPDF hx_pos μ hS',
      truncNormLogLik_eq_sum_log_truncNormPDF hx_pos μ_hat hS]
    exact hmax_ll (show (μ, S) ∈ _ from ⟨mem_univ _, hS'⟩)
  have hpd := sampleScatter_posDef_of_score_equations (by norm_num) x μ_hat hS hscores.1 hscores.2
  exact ⟨x, μ_hat, S_hat, hS, hx_pos, hmax_ll, hmax_sum, hpd.2, hnec1, hnec2⟩

end Papers.arxiv_2303_10287
