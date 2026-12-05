module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Useful Bounds, Spectral Contraction, and Convergence Recurrence for FedDec

Formalizes the auxiliary inequalities from Appendix A.1 (`versions/arxiv/7_A1_useful_bounds.tex`),
the diminishing-stepsize convergence recurrence Lemma (`\label{lem:technical_lemma_Li}` in
`versions/arxiv/4_analysis.tex`), and the smoothness / strong-convexity calculus for averaged
objectives (`versions/arxiv/3_model_and_algorithm.tex`) of `arXiv:2306.06715v1`.

## Main declarations

- **Appendix A.1 bounds**:
  - `Papers.arxiv_2306_06715.fact_cs_am_gm`: $-2\langle u, v\rangle \le \delta^{-1}\|u\|^2 +
    \delta\|v\|^2$ for $\delta > 0$.
  - `Papers.arxiv_2306_06715.fact_frobenius_add_sq_le`: $\|A + B\|_F^2 \le (1 + \alpha^{-1})
    \|A\|_F^2 + (1 + \alpha)\|B\|_F^2$ for $\alpha > 0$.
  - `Papers.arxiv_2306_06715.fact_frobenius_mul_one_sub_avg_le`:
    $\|A (I - n^{-1} \mathbf{1}\mathbf{1}^T)\|_F^2 \le \|A\|_F^2$.
  - `Papers.arxiv_2306_06715.fact_symm_quadratic_le_secondEigenvalueAbs`: spectral-gap
    Rayleigh bound on $\mathbf{1}^\perp$ for symmetric matrices with
    $\mathbf{1}^T M = \mathbf{1}^T$.
  - `Papers.arxiv_2306_06715.secondEigenvalueAbs_mul_transpose_self`: $|\lambda_2(W W^T)| =
    |\lambda_2(W)|^2$ for symmetric matrices with $\mathbf{1}^T W = \mathbf{1}^T$.
- **Recurrence lemma**:
  - `Papers.arxiv_2306_06715.technical_lemma_li_sharp`,
    `Papers.arxiv_2306_06715.technical_lemma_li`: $O(1/t)$ decay under diminishing stepsize
    $\eta_t = \frac{2}{\mu(\gamma + t)}$.
- **Optimization calculus**:
  - `Papers.arxiv_2306_06715.hasLipschitzGrad_iff_quad_upper_bound_of_convexOn`,
    `Papers.arxiv_2306_06715.existsUnique_isMinOn_of_strongConvexOn`,
    `Papers.arxiv_2306_06715.hasLipschitzGrad_avg`,
    `Papers.arxiv_2306_06715.strongConvexOn_avg`,
    `Papers.arxiv_2306_06715.norm_gradient_sq_le_two_mul_sub`,
    `Papers.arxiv_2306_06715.mul_norm_sub_le_norm_gradient`.

## Source correspondence

- `versions/arxiv/7_A1_useful_bounds.tex`.
- `versions/arxiv/4_analysis.tex` (`\label{lem:technical_lemma_Li}`, line 20 remark).
- `versions/arxiv/3_model_and_algorithm.tex` (equations `\eqref{eq:smoothness}`,
  `\eqref{eq:smooth_dFxdFx_leq_Lxy}`, `\eqref{eq:smooth_df2_leq_ffs}`, and strong convexity
  gradient lower bound).

## Formalization Notes

- Fact 4 (`versions/arxiv/7_A1_useful_bounds.tex:34`) omits the $1/n$ factor in
  $x_{\mathrm{avg}} = \mathbf{1}^T \mathbf{x}$; formalized with $x_{\mathrm{avg}} = \frac{1}{n}
  \mathbf{1}^T \mathbf{x}$ (counterexample in `Errata.lean`).
- Lemma 4 (`versions/arxiv/4_analysis.tex:86`) states $\gamma > 0$ where $\gamma^2 + \gamma \ge 1$
  (for nonnegative sequences, or $\gamma \ge 1$ unconditionally) is needed; both repairs proved here
  with sharp counterexamples in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators
open Finset

/-! ### Appendix A.1: Elementary Inner-Product and Frobenius Bounds -/

/-- Weighted Cauchy–Schwarz / AM–GM cross-term bound: for vectors `u, v`
in a real inner product space and `0 < δ`, `-2 * ⟪u, v⟫ ≤ (1 / δ) * ‖u‖ ^ 2 + δ * ‖v‖ ^ 2`. -/
theorem fact_cs_am_gm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {δ : ℝ} (hδ : 0 < δ) :
    -2 * ⟪u, v⟫ ≤ (1 / δ) * ‖u‖ ^ 2 + δ * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖(Real.sqrt δ)⁻¹ • u + Real.sqrt δ • v‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg δ)),
    Real.norm_of_nonneg (Real.sqrt_nonneg δ), real_inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt hδ.le,
    show (Real.sqrt δ)⁻¹ * (Real.sqrt δ * ⟪u, v⟫) = ⟪u, v⟫ by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ).ne', one_mul]] at hsq
  rw [one_div]
  linarith

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Matrix Frobenius specialization of `fact_cs_am_gm`. -/
theorem fact_cs_am_gm_matrix {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) {δ : ℝ} (hδ : 0 < δ) :
    -2 * ⟪A, B⟫ ≤ (1 / δ) * ‖A‖ ^ 2 + δ * ‖B‖ ^ 2 :=
  fact_cs_am_gm A B hδ

/-- Young-type squared norm inequality in a real inner product space:
`‖u + v‖ ^ 2 ≤ (1 + α⁻¹) * ‖u‖ ^ 2 + (1 + α) * ‖v‖ ^ 2` for `0 < α`. -/
theorem fact_add_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {α : ℝ} (hα : 0 < α) :
    ‖u + v‖ ^ 2 ≤ (1 + α⁻¹) * ‖u‖ ^ 2 + (1 + α) * ‖v‖ ^ 2 := by
  have hcs := fact_cs_am_gm u (-v) hα
  rw [inner_neg_right, norm_neg] at hcs
  rw [norm_add_sq_real]
  rw [one_div] at hcs
  linarith

/-- Frobenius-norm triangle/Young bound: for matrices
`A, B : Matrix m n ℝ` and `0 < α`,
`‖A + B‖ ^ 2 ≤ (1 + α⁻¹) * ‖A‖ ^ 2 + (1 + α) * ‖B‖ ^ 2` under the Frobenius norm. -/
theorem fact_frobenius_add_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) {α : ℝ} (hα : 0 < α) :
    ‖A + B‖ ^ 2 ≤ (1 + α⁻¹) * ‖A‖ ^ 2 + (1 + α) * ‖B‖ ^ 2 :=
  fact_add_norm_sq_le A B hα

/-- Centering a finite family of vectors reduces its sum of squared norms:
`∑ i, ‖z i - (n : ℝ)⁻¹ • ∑ j, z j‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2`. -/
theorem sum_norm_sub_avg_sq_le {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : Fin n → E) :
    ∑ i : Fin n, ‖z i - ((n : ℝ)⁻¹ • ∑ j : Fin n, z j)‖ ^ 2 ≤ ∑ i : Fin n, ‖z i‖ ^ 2 := by
  let zbar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, z j
  have hsum : ∑ i : Fin n, ⟪z i - zbar, zbar⟫ = 0 := by
    simp only [inner_sub_left, sum_sub_distrib, ← sum_inner]
    have hcard : ∑ _ : Fin n, zbar = ∑ j : Fin n, z j := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      rw [sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      dsimp only [zbar]
      rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
    rw [hcard, sub_self]
  have hid : ∑ i : Fin n, ‖z i‖ ^ 2 =
      ∑ i : Fin n, ‖z i - zbar‖ ^ 2 + ∑ i : Fin n, ‖zbar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖z i‖ ^ 2
        = ∑ i : Fin n, ‖(z i - zbar) + zbar‖ ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_; rw [sub_add_cancel]
      _ = ∑ i : Fin n, (‖z i - zbar‖ ^ 2 + 2 * ⟪z i - zbar, zbar⟫ + ‖zbar‖ ^ 2) := by
          refine sum_congr rfl fun i _ ↦ norm_add_sq_real _ _
      _ = ∑ i : Fin n, ‖z i - zbar‖ ^ 2 + 2 * ∑ i : Fin n, ⟪z i - zbar, zbar⟫ +
            ∑ i : Fin n, ‖zbar‖ ^ 2 := by
          simp only [sum_add_distrib, mul_sum]
      _ = ∑ i : Fin n, ‖z i - zbar‖ ^ 2 + ∑ i : Fin n, ‖zbar‖ ^ 2 := by
          rw [hsum, mul_zero, add_zero]
  have hnn : 0 ≤ ∑ i : Fin n, ‖zbar‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Centering projection contraction in Frobenius norm:
`‖A * (1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ : Fin n ↦ 1)‖ ^ 2 ≤ ‖A‖ ^ 2`. -/
theorem fact_frobenius_mul_one_sub_avg_le {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * (1 - (n : ℝ)⁻¹ • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have hsq (M : Matrix (Fin m) (Fin n) ℝ) : ‖M‖ ^ 2 = ∑ r : Fin m, ∑ j : Fin n, (M r j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [hsq, hsq]
  refine sum_le_sum fun r _ ↦ ?_
  have hrow := sum_norm_sub_avg_sq_le (n := n) (E := ℝ) (fun j ↦ A r j)
  simp_rw [Real.norm_eq_abs, sq_abs] at hrow
  refine hrow.trans_eq' ?_
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, mul_sub, sum_sub_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul]
  ring

end FrobeniusBounds

/-! ### Appendix A.1: Spectral-Gap Rayleigh Bound on $\mathbf{1}^\perp$ -/

section SpectralGapRayleigh

variable {n : ℕ}

private noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

@[simp]
private lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

private lemma onesVec_ne_zero [NeZero n] : onesVec n ≠ 0 := by
  intro h
  have : onesVec n 0 = (0 : EuclideanSpace ℝ (Fin n)) 0 := congrArg (fun v ↦ v 0) h
  simp at this

private noncomputable def onesOrth (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ onesVec n)ᗮ

private lemma mem_onesOrth_iff (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ onesOrth n ↔ ∑ i : Fin n, v i = 0 := by
  rw [onesOrth, Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [star_trivial]

private lemma toEuclideanLin_onesVec {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1) :
    M.toEuclideanLin (onesVec n) = onesVec n := by
  have hRow : M *ᵥ (1 : Fin n → ℝ) = 1 := by
    rw [← Matrix.vecMul_transpose, hSymm.eq]
    exact hCol
  ext i
  have hi := congrFun hRow i
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onesVec] using hi

private lemma mapsTo_onesOrth {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1) :
    ∀ v ∈ onesOrth n, M.toEuclideanLin v ∈ onesOrth n := by
  intro v hv
  have hT : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSymm)
  rw [onesOrth, Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← hT (onesVec n) v, toEuclideanLin_onesVec hSymm hCol]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv

private noncomputable def restrictOnesOrth {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1) :
    onesOrth n →ₗ[ℝ] onesOrth n :=
  M.toEuclideanLin.restrict (mapsTo_onesOrth hSymm hCol)

private lemma isSymmetric_restrictOnesOrth {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1) :
    (restrictOnesOrth hSymm hCol).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hSymm)).restrict_invariant (mapsTo_onesOrth hSymm hCol)

private lemma charpoly_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) :
    M.toEuclideanLin.charpoly = M.charpoly := by
  rw [← LinearMap.charpoly_toMatrix M.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1; ext i j
  simp [LinearMap.toMatrix_apply, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
    Matrix.mulVec_single]

private lemma charpoly_eq_X_sub_one_mul_restrict [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1) :
    M.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
      (restrictOnesOrth hSymm hCol).charpoly := by
  rw [← charpoly_toEuclideanLin M]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ onesVec n
  have hcompl : IsCompl V (onesOrth n) := V.isCompl_orthogonal
  let e : (V × onesOrth n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.prodEquivOfIsCompl V (onesOrth n) hcompl
  have hconj : e.conj (LinearMap.id.prodMap (restrictOnesOrth hSymm hCol)) = M.toEuclideanLin := by
    apply LinearMap.ext; intro x
    obtain ⟨⟨v, w⟩, rfl⟩ := e.surjective x
    have hv : M.toEuclideanLin (v : EuclideanSpace ℝ (Fin n)) = v := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
      rw [← hc, map_smul, toEuclideanLin_onesVec hSymm hCol]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
    dsimp only [e]
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add, hv]
    rfl
  rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]; congr 1
  let bV : Module.Basis (Fin 1) ℝ V := (Module.Basis.singleton (Fin 1) ℝ).map
    (LinearEquiv.ofFinrankEq ℝ V
      (by rw [Module.finrank_self, finrank_span_singleton (onesVec_ne_zero (n := n))]))
  rw [← LinearMap.charpoly_toMatrix LinearMap.id bV, LinearMap.toMatrix_id,
    ← Matrix.diagonal_one, Matrix.charpoly_diagonal]; simp

private lemma abs_restrict_eigenvalue_le_secondEigenvalueAbs [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1)
    (j : Fin (Module.finrank ℝ (onesOrth n))) :
    |(isSymmetric_restrictOnesOrth hSymm hCol).eigenvalues rfl j| ≤ M.secondEigenvalueAbs := by
  let T := isSymmetric_restrictOnesOrth hSymm hCol
  let μ : Fin (Module.finrank ℝ (onesOrth n)) → ℝ := T.eigenvalues rfl
  have hcp : M.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
      ∏ k, (Polynomial.X - Polynomial.C (μ k)) := by
    rw [charpoly_eq_X_sub_one_mul_restrict hSymm hCol, T.charpoly_eq rfl]
    rfl
  have hcpC : (M.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
        ∏ k, (Polynomial.X - Polynomial.C (μ k : ℂ)) := by
    change (M.map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map M Complex.ofRealHom, hcp]
    simp [Polynomial.map_mul, Polynomial.map_prod]
  let p : Polynomial ℂ := ∏ k, (Polynomial.X - Polynomial.C (μ k : ℂ))
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hq0 : (Polynomial.X - Polynomial.C (1 : ℂ)) * p ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hp0
  have hle : ∀ r : ℂ,
      ((r ≠ 1 ∧ (M.map Complex.ofReal).charpoly.IsRoot r) ∨
        (r = 1 ∧ 2 ≤ (M.map Complex.ofReal).charpoly.rootMultiplicity 1)) →
      ‖r‖ ≤ M.secondEigenvalueAbs :=
    (Matrix.secondEigenvalueAbs_le_iff (Matrix.secondEigenvalueAbs_nonneg M)).mp le_rfl
  change |μ j| ≤ M.secondEigenvalueAbs
  by_cases hj : μ j = 1
  · have hp_root : p.IsRoot (1 : ℂ) := by
      simp only [p, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff, sub_eq_zero]
      exact ⟨j, mem_univ j, by exact_mod_cast hj.symm⟩
    have hrm : (M.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
        1 + p.rootMultiplicity 1 := by
      rw [hcpC, Polynomial.rootMultiplicity_mul hq0, Polynomial.rootMultiplicity_X_sub_C]
      simp
    have h2 : 2 ≤ (M.map Complex.ofReal).charpoly.rootMultiplicity 1 := by
      have := (Polynomial.rootMultiplicity_pos hp0).mpr hp_root
      omega
    simpa [hj] using hle 1 (Or.inr ⟨rfl, h2⟩)
  · have hneC : (μ j : ℂ) ≠ 1 := by exact_mod_cast hj
    have hrC : (M.map Complex.ofReal).charpoly.IsRoot (μ j : ℂ) := by
      rw [hcpC]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff,
        sub_eq_zero]
      exact Or.inr ⟨j, mem_univ j, rfl⟩
    simpa [Complex.norm_real, Real.norm_eq_abs] using hle (μ j : ℂ) (Or.inl ⟨hneC, hrC⟩)

/-- Spectral-gap Rayleigh inequality on mean-zero vectors:
for a symmetric matrix `M : Matrix (Fin n) (Fin n) ℝ` with `1 ᵥ* M = 1`, any `x : Fin n → ℝ`
satisfies `(x - xAvg • 1) ⬝ᵥ (M *ᵥ (x - xAvg • 1)) ≤ M.secondEigenvalueAbs * ∑ i, (x i - xAvg)^2`
where `xAvg = (n : ℝ)⁻¹ * ∑ i, x i`. -/
theorem fact_symm_quadratic_le_secondEigenvalueAbs [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hSymm : M.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* M = 1)
    (x : Fin n → ℝ) :
    let xAvg : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
    let y : Fin n → ℝ := fun i ↦ x i - xAvg
    y ⬝ᵥ (M *ᵥ y) ≤ M.secondEigenvalueAbs * ∑ i : Fin n, (y i) ^ 2 := by
  intro xAvg y
  let yLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hy_mem : yLp ∈ onesOrth n := by
    rw [mem_onesOrth_iff]
    change ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) = 0
    rw [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul, sub_self]
  let w : onesOrth n := ⟨yLp, hy_mem⟩
  let T := isSymmetric_restrictOnesOrth hSymm hCol
  let b := T.eigenvectorBasis rfl
  have hdiag : y ⬝ᵥ (M *ᵥ y) =
      ∑ j : Fin (Module.finrank ℝ (onesOrth n)), T.eigenvalues rfl j * ‖b.repr w j‖ ^ 2 := by
    have hinner : y ⬝ᵥ (M *ᵥ y) = ⟪(restrictOnesOrth hSymm hCol) w, w⟫ := by
      change y ⬝ᵥ (M *ᵥ y) = ⟪M.toEuclideanLin yLp, yLp⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.toLpLin_apply, yLp]
    rw [hinner, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_congr rfl fun j _ ↦ ?_
    have hev := T.eigenvectorBasis_apply_self_apply rfl w j
    change (b.repr w) j * star ((b.repr ((restrictOnesOrth hSymm hCol) w)) j) =
      T.eigenvalues rfl j * ‖(b.repr w) j‖ ^ 2
    dsimp only [b] at hev ⊢
    rw [hev, star_trivial, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hparseval : ∑ j : Fin (Module.finrank ℝ (onesOrth n)), ‖b.repr w j‖ ^ 2 =
      ∑ i : Fin n, (y i) ^ 2 := by
    have hp := b.sum_sq_norm_inner_right w
    simp_rw [← b.repr_apply_apply] at hp
    have hwnorm : ‖w‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      change ‖yLp‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2
      rw [PiLp.norm_sq_eq_of_L2]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    exact hp.trans hwnorm
  rw [hdiag, ← hparseval, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (abs_restrict_eigenvalue_le_secondEigenvalueAbs hSymm hCol j))
    (sq_nonneg _)

/-- For a symmetric matrix `W` satisfying `1 ᵥ* W = 1`, the second-largest eigenvalue modulus of
`W * Wᵀ` equals the square of the second-largest eigenvalue modulus of `W` (`|\hat{\lambda}_2| =
|\lambda_2|^2`). -/
theorem secondEigenvalueAbs_mul_transpose_self [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm) (hCol : (1 : Fin n → ℝ) ᵥ* W = 1) :
    (W * Wᵀ).secondEigenvalueAbs = W.secondEigenvalueAbs ^ 2 := by
  have hWWt : W * Wᵀ = W ^ 2 := by rw [hSymm.eq, sq]
  have hSymm2 : (W * Wᵀ).IsSymm := by rw [hWWt]; exact hSymm.pow 2
  have hCol2 : (1 : Fin n → ℝ) ᵥ* (W * Wᵀ) = 1 := by
    rw [hWWt, sq, ← Matrix.vecMul_vecMul, hCol, hCol]
  let T := isSymmetric_restrictOnesOrth hSymm hCol
  have hT2_eq : restrictOnesOrth hSymm2 hCol2 = (restrictOnesOrth hSymm hCol) ^ 2 := by
    ext ⟨v, hv⟩ i
    change ((W * Wᵀ).toEuclideanLin v) i =
      (W.toEuclideanLin (W.toEuclideanLin v)) i
    have hmul : (W * Wᵀ).toEuclideanLin = W.toEuclideanLin ∘ₗ W.toEuclideanLin := by
      rw [hWWt, sq]
      exact Matrix.toLpLin_mul 2 2 2 W W
    rw [hmul, LinearMap.comp_apply]
  let b := T.eigenvectorBasis rfl
  let μ : Fin (Module.finrank ℝ (onesOrth n)) → ℝ := T.eigenvalues rfl
  have hcp2 : (W * Wᵀ).charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
      ∏ j, (Polynomial.X - Polynomial.C (μ j ^ 2)) := by
    rw [charpoly_eq_X_sub_one_mul_restrict hSymm2 hCol2]
    congr 1
    rw [← LinearMap.charpoly_toMatrix (restrictOnesOrth hSymm2 hCol2) b.toBasis, hT2_eq]
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis ((restrictOnesOrth hSymm hCol) ^ 2) =
        Matrix.diagonal (fun j ↦ μ j ^ 2) := by
      ext i j
      rw [LinearMap.toMatrix_apply, sq, mul_apply_eq_comp, b.coe_toBasis]
      have hact : restrictOnesOrth hSymm hCol (b j) = μ j • b j := T.apply_eigenvectorBasis rfl j
      have hact2 : restrictOnesOrth hSymm hCol (restrictOnesOrth hSymm hCol (b j)) =
          (μ j ^ 2) • b j := by
        rw [hact, map_smul, hact, smul_smul, sq]
      rw [hact2, map_smul, Finsupp.smul_apply, ← b.coe_toBasis, Module.Basis.repr_self,
        smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji, hji.symm]
    rw [hdiag, Matrix.charpoly_diagonal]
  have hcp2C : ((W * Wᵀ).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
        ∏ j, (Polynomial.X - Polynomial.C ((μ j ^ 2 : ℝ) : ℂ)) := by
    change ((W * Wᵀ).map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map _ Complex.ofRealHom, hcp2]
    simp [Polynomial.map_mul, Polynomial.map_prod]
  let p2 : Polynomial ℂ := ∏ j, (Polynomial.X - Polynomial.C ((μ j ^ 2 : ℝ) : ℂ))
  have hp20 : p2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hq20 : (Polynomial.X - Polynomial.C (1 : ℂ)) * p2 ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hp20
  refine le_antisymm ?_ ?_
  · rw [Matrix.secondEigenvalueAbs_le_iff (sq_nonneg _)]
    intro r hr
    rcases hr with ⟨hne, hrRoot⟩ | ⟨rfl, hmult⟩
    · rw [hcp2C] at hrRoot
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff,
        sub_eq_zero] at hrRoot
      obtain ⟨j, _, hj⟩ := hrRoot.resolve_left hne
      rw [hj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (μ j)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_restrict_eigenvalue_le_secondEigenvalueAbs hSymm hCol j) 2
    · rw [hcp2C, Polynomial.rootMultiplicity_mul hq20, Polynomial.rootMultiplicity_X_sub_C] at hmult
      simp only [↓reduceIte] at hmult
      have hp2_root : p2.IsRoot (1 : ℂ) := (Polynomial.rootMultiplicity_pos hp20).mp (by omega)
      simp only [p2, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff, sub_eq_zero] at hp2_root
      obtain ⟨j, _, hj⟩ := hp2_root
      have hjR : μ j ^ 2 = 1 := by exact_mod_cast hj.symm
      have hj_abs : |μ j| = 1 := by
        have hsq := sq_abs (μ j)
        nlinarith [abs_nonneg (μ j)]
      have h1_le : (1 : ℝ) ≤ W.secondEigenvalueAbs :=
        hj_abs ▸ abs_restrict_eigenvalue_le_secondEigenvalueAbs hSymm hCol j
      rw [norm_one]
      nlinarith
  · rw [← Real.sqrt_le_sqrt_iff (Matrix.secondEigenvalueAbs_nonneg _),
      Real.sqrt_sq (Matrix.secondEigenvalueAbs_nonneg _)]
    rw [Matrix.secondEigenvalueAbs_le_iff (Real.sqrt_nonneg _)]
    have hcp1 : W.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
        ∏ j, (Polynomial.X - Polynomial.C (μ j)) := by
      rw [charpoly_eq_X_sub_one_mul_restrict hSymm hCol, T.charpoly_eq rfl]
      rfl
    have hcp1C : (W.map Complex.ofReal).charpoly =
        (Polynomial.X - Polynomial.C (1 : ℂ)) *
          ∏ j, (Polynomial.X - Polynomial.C (μ j : ℂ)) := by
      change (W.map Complex.ofRealHom).charpoly = _
      rw [Matrix.charpoly_map _ Complex.ofRealHom, hcp1]
      simp [Polynomial.map_mul, Polynomial.map_prod]
    let p1 : Polynomial ℂ := ∏ j, (Polynomial.X - Polynomial.C (μ j : ℂ))
    have hp10 : p1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    have hq10 : (Polynomial.X - Polynomial.C (1 : ℂ)) * p1 ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hp10
    have hle2 : ∀ r : ℂ,
        ((r ≠ 1 ∧ ((W * Wᵀ).map Complex.ofReal).charpoly.IsRoot r) ∨
          (r = 1 ∧ 2 ≤ ((W * Wᵀ).map Complex.ofReal).charpoly.rootMultiplicity 1)) →
        ‖r‖ ≤ (W * Wᵀ).secondEigenvalueAbs :=
      (Matrix.secondEigenvalueAbs_le_iff (Matrix.secondEigenvalueAbs_nonneg _)).mp le_rfl
    intro r hr
    rcases hr with ⟨hne, hrRoot⟩ | ⟨rfl, hmult⟩
    · rw [hcp1C] at hrRoot
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff,
        sub_eq_zero] at hrRoot
      obtain ⟨j, _, hj⟩ := hrRoot.resolve_left hne
      have hr_eq : ‖r‖ = |μ j| := by rw [hj, Complex.norm_real, Real.norm_eq_abs]
      rw [hr_eq, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      refine Real.sqrt_le_sqrt ?_
      by_cases hj1 : μ j ^ 2 = 1
      · have hp2_root : p2.IsRoot (1 : ℂ) := by
          simp only [p2, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff, sub_eq_zero]
          exact ⟨j, mem_univ j, by exact_mod_cast hj1.symm⟩
        have hrm : ((W * Wᵀ).map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
            1 + p2.rootMultiplicity 1 := by
          rw [hcp2C, Polynomial.rootMultiplicity_mul hq20, Polynomial.rootMultiplicity_X_sub_C]
          simp
        have h2 : 2 ≤ ((W * Wᵀ).map Complex.ofReal).charpoly.rootMultiplicity 1 := by
          have := (Polynomial.rootMultiplicity_pos hp20).mpr hp2_root; omega
        simpa [hj1] using hle2 1 (Or.inr ⟨rfl, h2⟩)
      · have hneC : ((μ j ^ 2 : ℝ) : ℂ) ≠ 1 := by exact_mod_cast hj1
        have hrC : ((W * Wᵀ).map Complex.ofReal).charpoly.IsRoot ((μ j ^ 2 : ℝ) : ℂ) := by
          rw [hcp2C]
          simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
            prod_eq_zero_iff, sub_eq_zero]
          exact Or.inr ⟨j, mem_univ j, rfl⟩
        have h := hle2 ((μ j ^ 2 : ℝ) : ℂ) (Or.inl ⟨hneC, hrC⟩)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
        exact h
    · rw [hcp1C, Polynomial.rootMultiplicity_mul hq10, Polynomial.rootMultiplicity_X_sub_C] at hmult
      simp only [↓reduceIte] at hmult
      have hp1_root : p1.IsRoot (1 : ℂ) := (Polynomial.rootMultiplicity_pos hp10).mp (by omega)
      simp only [p1, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff, sub_eq_zero] at hp1_root
      obtain ⟨j, _, hj⟩ := hp1_root
      have hj1 : μ j = 1 := by exact_mod_cast hj.symm
      have hp2_root : p2.IsRoot (1 : ℂ) := by
        simp only [p2, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff, sub_eq_zero]
        exact ⟨j, mem_univ j, by simp [hj1]⟩
      have hrm : ((W * Wᵀ).map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
          1 + p2.rootMultiplicity 1 := by
        rw [hcp2C, Polynomial.rootMultiplicity_mul hq20, Polynomial.rootMultiplicity_X_sub_C]
        simp
      have h2 : 2 ≤ ((W * Wᵀ).map Complex.ofReal).charpoly.rootMultiplicity 1 := by
        have := (Polynomial.rootMultiplicity_pos hp20).mpr hp2_root; omega
      have h1_le : (1 : ℝ) ≤ (W * Wᵀ).secondEigenvalueAbs := by
        simpa using hle2 1 (Or.inr ⟨rfl, h2⟩)
      simpa using Real.sqrt_le_sqrt h1_le

end SpectralGapRayleigh

/-! ### Lemma 4: Technical Diminishing-Stepsize Recurrence -/

/-- Sharp diminishing-stepsize recurrence bound for nonnegative
initial error `0 ≤ Δ 1`: if `0 < μ`, `0 ≤ B`, `0 < γ`, `1 ≤ γ ^ 2 + γ`, `0 ≤ Δ 1`,
`η t = 2 / (μ * (γ + t))`, and `Δ (t + 1) ≤ (1 - μ * η t) * Δ t + (η t)^2 * B` for all `1 ≤ t`,
then `Δ t ≤ max (4 * B / μ ^ 2) ((γ + 1) * Δ 1) / (γ + t)` for all `1 ≤ t`. -/
theorem technical_lemma_li_sharp {μ B γ : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B) (hγ0 : 0 < γ)
    (hγ : 1 ≤ γ ^ 2 + γ) {Δ η : ℕ → ℝ} (hΔ1 : 0 ≤ Δ 1)
    (hη : ∀ t : ℕ, 1 ≤ t → η t = 2 / (μ * (γ + t)))
    (hrec : ∀ t : ℕ, 1 ≤ t → Δ (t + 1) ≤ (1 - μ * η t) * Δ t + (η t) ^ 2 * B) :
    ∀ t : ℕ, 1 ≤ t → Δ t ≤ max (4 * B / μ ^ 2) ((γ + 1) * Δ 1) / (γ + t) := by
  let v : ℝ := max (4 * B / μ ^ 2) ((γ + 1) * Δ 1)
  have hv_nonneg : 0 ≤ v := le_max_of_le_left (by positivity)
  have hv_B : 4 * B / μ ^ 2 ≤ v := le_max_left _ _
  have hv_1 : (γ + 1) * Δ 1 ≤ v := le_max_right _ _
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have hpos : 0 < γ + (1 : ℕ) := by push_cast; linarith
    rw [le_div_iff₀ hpos]
    push_cast
    linarith [hv_1]
  | succ t ht ih =>
    rcases eq_or_lt_of_le ht with rfl | ht2
    · rcases le_or_gt 1 γ with hγ1 | hγ1
      · have hγt_pos : 0 < γ + (1 : ℝ) := by linarith
        have hγt1_pos : 0 < γ + ((1 + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hη1 : η 1 = 2 / (μ * (γ + (1 : ℕ))) := hη 1 le_rfl
        have hcoeff_nonneg : 0 ≤ 1 - μ * η 1 := by
          rw [hη1]; push_cast
          have hmul : μ * (2 / (μ * (γ + 1))) = 2 / (γ + 1) := by field_simp [hμ.ne']
          rw [hmul, sub_nonneg, div_le_one hγt_pos]; linarith
        have hstep := hrec 1 le_rfl
        have h1 : (1 - μ * η 1) * Δ 1 ≤ (1 - μ * η 1) * (v / (γ + (1 : ℕ))) :=
          mul_le_mul_of_nonneg_left ih hcoeff_nonneg
        have hB_le : (η 1) ^ 2 * B ≤ v / (γ + (1 : ℕ)) ^ 2 := by
          rw [hη1]; push_cast
          have hident : (2 / (μ * (γ + 1))) ^ 2 * B = (4 * B / μ ^ 2) / (γ + 1) ^ 2 := by
            field_simp [hμ.ne', hγt_pos.ne']; ring
          rw [hident]
          exact div_le_div_of_nonneg_right hv_B (sq_nonneg _)
        have h2 : (1 - μ * η 1) * (v / (γ + (1 : ℕ))) + v / (γ + (1 : ℕ)) ^ 2 =
            γ * v / (γ + 1) ^ 2 := by
          rw [hη1]; push_cast; field_simp [hμ.ne', hγt_pos.ne']; ring
        have h3 : γ * v / (γ + 1) ^ 2 ≤ v / (γ + ((1 + 1 : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hγt_pos) hγt1_pos]
          push_cast
          have hdiff : v * (γ + 1) ^ 2 - γ * v * (γ + (1 + 1)) = v := by ring
          linarith
        linarith
      · have hγ1_pos : 0 < γ + 1 := by linarith
        have hγ2_pos : 0 < γ + ((1 + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hη1 : η 1 = 2 / (μ * (γ + (1 : ℕ))) := hη 1 le_rfl
        have hcoeff_nonpos : 1 - μ * η 1 ≤ 0 := by
          rw [hη1]; push_cast
          have hmul : μ * (2 / (μ * (γ + 1))) = 2 / (γ + 1) := by field_simp [hμ.ne']
          rw [hmul, sub_nonpos, one_le_div hγ1_pos]; linarith
        have hdrop : (1 - μ * η 1) * Δ 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hΔ1
        have hstep := hrec 1 le_rfl
        have hB_le : (η 1) ^ 2 * B ≤ v / (γ + ((1 + 1 : ℕ) : ℝ)) := by
          rw [hη1]; push_cast
          have hident : (2 / (μ * (γ + 1))) ^ 2 * B = (4 * B / μ ^ 2) / (γ + 1) ^ 2 := by
            field_simp [hμ.ne', hγ1_pos.ne']; ring
          rw [hident]
          refine (div_le_div_of_nonneg_right hv_B (sq_nonneg _)).trans ?_
          rw [div_le_div_iff₀ (sq_pos_of_pos hγ1_pos) (by linarith)]
          nlinarith
        linarith
    · have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      have hγt_ge2 : (2 : ℝ) ≤ γ + (t : ℝ) := by linarith
      have hγt_pos : 0 < γ + (t : ℝ) := by linarith
      have hγt1_pos : 0 < γ + ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hηt : η t = 2 / (μ * (γ + t)) := hη t ht
      have hcoeff_nonneg : 0 ≤ 1 - μ * η t := by
        rw [hηt]
        have hmul : μ * (2 / (μ * (γ + t))) = 2 / (γ + t) := by field_simp [hμ.ne']
        rw [hmul, sub_nonneg]
        exact (div_le_one hγt_pos).mpr hγt_ge2
      have hstep := hrec t ht
      have h1 : (1 - μ * η t) * Δ t ≤ (1 - μ * η t) * (v / (γ + t)) :=
        mul_le_mul_of_nonneg_left ih hcoeff_nonneg
      have hB_le : (η t) ^ 2 * B ≤ v / (γ + t) ^ 2 := by
        rw [hηt]
        have hident : (2 / (μ * (γ + t))) ^ 2 * B = (4 * B / μ ^ 2) / (γ + t) ^ 2 := by
          field_simp [hμ.ne', hγt_pos.ne']; ring
        rw [hident]
        exact div_le_div_of_nonneg_right hv_B (sq_nonneg _)
      have h2 : (1 - μ * η t) * (v / (γ + t)) + v / (γ + t) ^ 2 =
          (γ + t - 1) * v / (γ + t) ^ 2 := by
        rw [hηt]; field_simp [hμ.ne', hγt_pos.ne']; ring
      have h3 : (γ + t - 1) * v / (γ + t) ^ 2 ≤ v / (γ + ((t + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hγt_pos) hγt1_pos]
        push_cast
        have hdiff : v * (γ + t) ^ 2 - (γ + t - 1) * v * (γ + (t + 1)) = v := by ring
        linarith
      linarith

/-- Diminishing-stepsize recurrence bound for `1 ≤ γ`
(valid for any real `Δ 1`): if `0 < μ`, `0 ≤ B`, `1 ≤ γ`, `η t = 2 / (μ * (γ + t))`, and
`Δ (t + 1) ≤ (1 - μ * η t) * Δ t + (η t)^2 * B` for all `1 ≤ t`, then
`Δ t ≤ max (4 * B / μ ^ 2) ((γ + 1) * Δ 1) / (γ + t)` for all `1 ≤ t`. -/
theorem technical_lemma_li {μ B γ : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B) (hγ : 1 ≤ γ)
    {Δ η : ℕ → ℝ}
    (hη : ∀ t : ℕ, 1 ≤ t → η t = 2 / (μ * (γ + t)))
    (hrec : ∀ t : ℕ, 1 ≤ t → Δ (t + 1) ≤ (1 - μ * η t) * Δ t + (η t) ^ 2 * B) :
    ∀ t : ℕ, 1 ≤ t → Δ t ≤ max (4 * B / μ ^ 2) ((γ + 1) * Δ 1) / (γ + t) := by
  let v : ℝ := max (4 * B / μ ^ 2) ((γ + 1) * Δ 1)
  have hv_nonneg : 0 ≤ v := le_max_of_le_left (by positivity)
  have hv_B : 4 * B / μ ^ 2 ≤ v := le_max_left _ _
  have hv_1 : (γ + 1) * Δ 1 ≤ v := le_max_right _ _
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have hpos : 0 < γ + (1 : ℕ) := by push_cast; linarith
    rw [le_div_iff₀ hpos]
    push_cast
    linarith [hv_1]
  | succ t ht ih =>
    have hγt_ge2 : (2 : ℝ) ≤ γ + (t : ℝ) := by
      have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hγt_pos : 0 < γ + (t : ℝ) := by linarith
    have hγt1_pos : 0 < γ + ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hηt : η t = 2 / (μ * (γ + t)) := hη t ht
    have hcoeff_nonneg : 0 ≤ 1 - μ * η t := by
      rw [hηt]
      have hmul : μ * (2 / (μ * (γ + t))) = 2 / (γ + t) := by field_simp [hμ.ne']
      rw [hmul, sub_nonneg]
      exact (div_le_one hγt_pos).mpr hγt_ge2
    have hstep := hrec t ht
    have h1 : (1 - μ * η t) * Δ t ≤ (1 - μ * η t) * (v / (γ + t)) :=
      mul_le_mul_of_nonneg_left ih hcoeff_nonneg
    have hB_le : (η t) ^ 2 * B ≤ v / (γ + t) ^ 2 := by
      rw [hηt]
      have hident : (2 / (μ * (γ + t))) ^ 2 * B = (4 * B / μ ^ 2) / (γ + t) ^ 2 := by
        field_simp [hμ.ne', hγt_pos.ne']; ring
      rw [hident]
      exact div_le_div_of_nonneg_right hv_B (sq_nonneg _)
    have h2 : (1 - μ * η t) * (v / (γ + t)) + v / (γ + t) ^ 2 =
        (γ + t - 1) * v / (γ + t) ^ 2 := by
      rw [hηt]
      field_simp [hμ.ne', hγt_pos.ne']
      ring
    have h3 : (γ + t - 1) * v / (γ + t) ^ 2 ≤ v / (γ + ((t + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hγt_pos) hγt1_pos]
      push_cast
      have hdiff : v * (γ + t) ^ 2 - (γ + t - 1) * v * (γ + (t + 1)) = v := by ring
      linarith
    linarith

/-! ### Smoothness and Strong Convexity Helpers for Averaged Objectives -/

section ConvexAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence of quadratic smoothness (`\eqref{eq:smoothness}`) and `L`-Lipschitz gradient
(`\eqref{eq:smooth_dFxdFx_leq_Lxy}`) on convex differentiable functions (`0 < L`). -/
theorem hasLipschitzGrad_iff_quad_upper_bound_of_convexOn {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    TauCeti.HasLipschitzGrad L f g ↔
      ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  refine ⟨fun h x y ↦ h.apply_le_add_inner_add_div_norm_sq x y,
    fun hub ↦ ⟨hL.le, hd, fun x y ↦ ?_⟩⟩
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hconv hd hub x y
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (g x - g y) (x - y)) hL.le
  rcases eq_or_lt_of_le (norm_nonneg (g x - g y)) with h0 | hpos
  · rw [← h0]; positivity
  · have hmul : ‖g x - g y‖ * ‖g x - g y‖ ≤ ‖g x - g y‖ * (L * ‖x - y‖) := by
      linarith [sq (‖g x - g y‖)]
    exact le_of_mul_le_mul_left hmul hpos

/-- `StrongConvexOn` is preserved by finite averaging `z ↦ (n : ℝ)⁻¹ * ∑ i, F i z`. -/
theorem strongConvexOn_avg {n : ℕ} [NeZero n] {μ : ℝ} {F : Fin n → E → ℝ}
    (hF : ∀ i, StrongConvexOn Set.univ μ (F i)) :
    StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i, F i z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦
    (hF i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_fin,
    nsmul_eq_mul] at hsum ⊢
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) =
      a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    field_simp [hn_pos.ne']
  nlinarith [hcancel]

/-- Existence and uniqueness of the global minimizer of a `μ`-strongly convex function (`0 < μ`)
on a finite-dimensional real inner product space `E`. -/
theorem existsUnique_isMinOn_of_strongConvexOn [FiniteDimensional ℝ E] {f : E → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  let φ : E → ℝ := fun x ↦ f x - μ / 2 * ‖x‖ ^ 2
  have hφ : ConvexOn ℝ Set.univ φ := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_cont : Continuous φ := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hφ)
  have hf_cont : Continuous f := by
    have heq : f = fun x ↦ φ x + μ / 2 * ‖x‖ ^ 2 := by ext x; simp [φ]
    rw [heq]
    exact hφ_cont.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image
    (continuous_abs.comp hφ_cont).continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg (φ 0)).trans
    (hB (Set.mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)))
  let a : ℝ := B + |φ 0|
  have ha0 : 0 ≤ a := by positivity
  have hlin : ∀ x : E, φ 0 - a * (‖x‖ + 1) ≤ φ x := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 1
    · have hxb : |φ x| ≤ B := hB (Set.mem_image_of_mem _ (by simpa [dist_zero_right] using hx))
      linarith [mul_nonneg ha0 (norm_nonneg x), (abs_le.mp hxb).1, le_abs_self (φ 0)]
    · push Not at hx
      have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
      let t : ℝ := ‖x‖⁻¹
      have huK : t • x ∈ Metric.closedBall (0 : E) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ t), t, inv_mul_cancel₀ hxpos.ne', le_refl]
      have hconv := hφ.2 (Set.mem_univ (0 : E)) (Set.mem_univ x)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)) (by positivity : 0 ≤ t) (by ring)
      rw [smul_zero, zero_add] at hconv
      change φ (t • x) ≤ (1 - t) * φ 0 + t * φ x at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hxpos.le
      have hrhs : ‖x‖ * ((1 - t) * φ 0 + t * φ x) = (‖x‖ - 1) * φ 0 + φ x := by
        dsimp [t]; field_simp
      rw [hrhs] at hmul
      have hub : |φ (t • x)| ≤ B := hB (Set.mem_image_of_mem _ huK)
      have h1 : -(B * ‖x‖) ≤ ‖x‖ * φ (t • x) := by nlinarith [(abs_le.mp hub).1]
      have h2 : ‖x‖ * φ 0 ≤ |φ 0| * ‖x‖ := by nlinarith [le_abs_self (φ 0)]
      linarith
  let K0 : ℝ := max (f 0 - φ 0 + a + a ^ 2 / μ) 0
  let R : ℝ := 1 + K0 / (μ / 4)
  have hsub : {x : E | f x ≤ f 0} ⊆ Metric.closedBall (0 : E) R := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcomp : a * ‖x‖ ≤ μ / 4 * ‖x‖ ^ 2 + a ^ 2 / μ := by
      have hnn : 0 ≤ μ / 4 * (‖x‖ - 2 * a / μ) ^ 2 := by positivity
      have hsq : μ / 4 * (‖x‖ - 2 * a / μ) ^ 2 = μ / 4 * ‖x‖ ^ 2 - a * ‖x‖ + a ^ 2 / μ := by
        field_simp; ring
      linarith
    have hf_eq : f x = φ x + μ / 2 * ‖x‖ ^ 2 := by simp [φ]
    have hq : μ / 4 * ‖x‖ ^ 2 ≤ K0 :=
      (by linarith [hlin x] : μ / 4 * ‖x‖ ^ 2 ≤ f 0 - φ 0 + a + a ^ 2 / μ).trans (le_max_left _ _)
    have hnorm_sq : ‖x‖ ^ 2 ≤ K0 / (μ / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hnorm_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
      rcases le_or_gt ‖x‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖x‖]; nlinarith]
    dsimp only [R]; linarith
  have hcomp_S : IsCompact {x : E | f x ≤ f 0} :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_le hf_cont continuous_const) hsub
  have h0_mem : (0 : E) ∈ {x : E | f x ≤ f 0} := by simp
  obtain ⟨xStar, _, hxStar_min⟩ := hcomp_S.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    by_cases hy : y ∈ {x : E | f x ≤ f 0}
    · exact hxStar_min hy
    · have hy' : ¬ f y ≤ f 0 := by simpa using hy
      exact (hxStar_min h0_mem).trans (lt_of_not_ge hy').le
  refine ⟨xStar, hmin, fun y hymin ↦ ?_⟩
  by_contra hne
  have hstrict := (hf.strictConvexOn hμ).2 (Set.mem_univ xStar) (Set.mem_univ y) (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : f xStar ≤ f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) := hmin (Set.mem_univ _)
  have heq : f xStar = f y := le_antisymm (hmin (Set.mem_univ y)) (hymin (Set.mem_univ xStar))
  simp only [smul_eq_mul] at hstrict
  linarith

end ConvexAverage

section OptimizationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Self-bounding gradient inequality (`\eqref{eq:smooth_df2_leq_ffs}`):
`‖gradient f z‖ ^ 2 ≤ 2 * L * (f z - f zStar)`. -/
theorem norm_gradient_sq_le_two_mul_sub {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) {zStar : E} (hmin : IsMinOn f Set.univ zStar)
    (z : E) :
    ‖gradient f z‖ ^ 2 ≤ 2 * L * (f z - f zStar) :=
  hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin z

/-- Strong-convexity gradient lower bound (`3_model_and_algorithm.tex:87`):
`μ * ‖z - zStar‖ ≤ ‖gradient f z‖` at a global minimizer `zStar`. -/
theorem mul_norm_sub_le_norm_gradient {μ L : ℝ} {f : E → ℝ}
    (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    {zStar : E} (hmin : IsMinOn f Set.univ zStar) (z : E) :
    μ * ‖z - zStar‖ ≤ ‖gradient f z‖ := by
  have h0 : gradient f zStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  simpa [h0] using TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hconv
    hsmooth.hasFDerivAt z zStar

/-- `HasLipschitzGrad` is preserved by finite averaging `z ↦ (n : ℝ)⁻¹ * ∑ i, F i z`, with
gradient `(n : ℝ)⁻¹ • ∑ i, gradient (F i) z`. -/
theorem hasLipschitzGrad_avg {n : ℕ} [NeZero n] {L : ℝ} {F : Fin n → E → ℝ}
    (hF : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i))) :
    TauCeti.HasLipschitzGrad L (fun z ↦ (n : ℝ)⁻¹ * ∑ i, F i z)
      (fun z ↦ (n : ℝ)⁻¹ • ∑ i, gradient (F i) z) := by
  have hL : 0 ≤ L := (hF 0).nonneg
  have hderiv : ∀ x : E, HasFDerivAt (fun z ↦ (n : ℝ)⁻¹ * ∑ i, F i z)
      (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i, gradient (F i) x)) x := fun x ↦ by
    have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, F i z)
        (∑ i : Fin n, innerSL ℝ (gradient (F i) x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hF i).hasFDerivAt x
    have hconst := hsum.const_smul ((n : ℝ)⁻¹)
    refine (hconst.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ rfl)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, innerSL_apply_apply, real_inner_smul_left, sum_inner,
      smul_eq_mul]
  refine ⟨hL, hderiv, fun x y ↦ ?_⟩
  have hsub : (n : ℝ)⁻¹ • ∑ i, gradient (F i) x - (n : ℝ)⁻¹ • ∑ i, gradient (F i) y =
      (n : ℝ)⁻¹ • ∑ i, (gradient (F i) x - gradient (F i) y) := by
    rw [← smul_sub, sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc (n : ℝ)⁻¹ * ‖∑ i, (gradient (F i) x - gradient (F i) y)‖
      ≤ (n : ℝ)⁻¹ * ∑ i, ‖gradient (F i) x - gradient (F i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (L * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hF i).lipschitz x y)
          (inv_nonneg.mpr hn_pos.le)
    _ = L * ‖x - y‖ := by
        rw [sum_const, card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- The gradient of an averaged `L`-smooth objective is the average of the local gradients. -/
theorem gradient_avg_eq {n : ℕ} [NeZero n] {L : ℝ} {F : Fin n → E → ℝ}
    (hF : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i))) (z : E) :
    gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i, F i x) z = (n : ℝ)⁻¹ • ∑ i, gradient (F i) z := by
  have hd := (hasLipschitzGrad_avg hF).hasFDerivAt z
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hd.congr_fderiv (by ext w; rfl))).gradient

/-- `HasLipschitzGrad` holds for `gradient f` of the average cost `f z = (n : ℝ)⁻¹ * ∑ i, F i z`. -/
theorem hasLipschitzGrad_avg_gradient {n : ℕ} [NeZero n] {L : ℝ} {F : Fin n → E → ℝ}
    (hF : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i))) :
    TauCeti.HasLipschitzGrad L (fun z ↦ (n : ℝ)⁻¹ * ∑ i, F i z)
      (gradient (fun z ↦ (n : ℝ)⁻¹ * ∑ i, F i z)) := by
  have h := hasLipschitzGrad_avg hF
  have hgrad : gradient (fun z ↦ (n : ℝ)⁻¹ * ∑ i, F i z) =
      fun z ↦ (n : ℝ)⁻¹ • ∑ i, gradient (F i) z := funext (gradient_avg_eq hF)
  simpa only [hgrad]

end OptimizationHelpers

end Papers.arxiv_2306_06715
