module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2301_03175.ProximalPoint
public import Papers.arxiv_2301_03175.SumOfSquares

/-!
# Tight Convergence Rate in Subgradient Norm of the Proximal Point Algorithm

This module completes the formalization of Guoyong Gu and Junfeng Yang, *Tight Convergence Rate in
Subgradient Norm of the Proximal Point Algorithm* (`arXiv:2301.03175v1`), establishing the tight
$O(1 / \sum_{i=1}^N \alpha_i)$ convergence rate of the proximal point algorithm (PPA) in residual
subgradient norm under both the standard Euclidean norm and an arbitrary positive-definite
$B$-weighted metric, together with exact sharpness witnesses in dimension one and in arbitrary
dimension $n \ge 1$, a concrete non-diagonal two-dimensional witness, and counterexamples
documenting the two statement/display discrepancies in `arXiv:2301.03175v1`.

All declarations reside in `namespace Papers.arxiv_2301_03175` and all proofs use only standard
Lean axioms.

## Main declarations

* **Radius-scaled and $B$-weighted PEP bounds**:
  `Papers.arxiv_2301_03175.subgradient_norm_le_div_stepSum`,
  `Papers.arxiv_2301_03175.subgradient_norm_sq_le_div_stepSum_sq`,
  `Papers.arxiv_2301_03175.weighted_pep_iff_standard_pep`,
  `Papers.arxiv_2301_03175.weighted_subgradient_norm_le_div_stepSum`.
* **Tight subgradient-norm convergence rate of the PPA**:
  `Papers.arxiv_2301_03175.IsPPASeq.weighted_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.IsPPASeq.subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.ppa_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.exists_subgradient_norm_le_ppa`,
  `Papers.arxiv_2301_03175.ppaIter_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.ppa_weighted_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.exists_weighted_subgradient_norm_le_ppa`,
  `Papers.arxiv_2301_03175.ppaIter_weighted_subgradient_mem_and_norm_le`.
* **Exact tightness, non-diagonal witness, and source-discrepancy counterexamples**:
  `Papers.arxiv_2301_03175.ppaIter_weighted_subgradient_norm_eq_fin_one`,
  `Papers.arxiv_2301_03175.exists_ppaIter_weighted_subgradient_norm_eq`,
  `Papers.arxiv_2301_03175.exists_fin_two_nondiag_ppa_witness`,
  `Papers.arxiv_2301_03175.conjecture_unweighted_subgradient_counterexample`,
  `Papers.arxiv_2301_03175.lagrangianA3_sos_mid_wrong_index_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:2301.03175v1`, lines 186–207 and
679–762):

* Radius scaling (lines 679–686): `Papers.arxiv_2301_03175.subgradient_norm_le_div_stepSum`,
  `Papers.arxiv_2301_03175.subgradient_norm_sq_le_div_stepSum_sq`.
*  (lines 687–698): `Papers.arxiv_2301_03175.ppa_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.exists_subgradient_norm_le_ppa`,
  `Papers.arxiv_2301_03175.ppaIter_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.IsPPASeq.subgradient_mem_and_norm_le`.
*  (lines 703–742):
  `Papers.arxiv_2301_03175.weighted_pep_iff_standard_pep`,
  `Papers.arxiv_2301_03175.weighted_subgradient_norm_le_div_stepSum`.
*  (lines 188–199) and Section 4 weighted corollary (lines 743–753):
  `Papers.arxiv_2301_03175.IsPPASeq.weighted_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.ppa_weighted_subgradient_mem_and_norm_le`,
  `Papers.arxiv_2301_03175.exists_weighted_subgradient_norm_le_ppa`,
  `Papers.arxiv_2301_03175.ppaIter_weighted_subgradient_mem_and_norm_le`.
*  (lines 200–206 and 754–755):
  `Papers.arxiv_2301_03175.ppaIter_weighted_subgradient_norm_eq_fin_one`,
  `Papers.arxiv_2301_03175.exists_ppaIter_weighted_subgradient_norm_eq`.

## Formalization Notes

Two minor typographical discrepancies in `arXiv:2301.03175v1` are recorded and resolved:

1. In  (line 198), under $\|x_0 - x_*\|_B \le R$, the particular subgradient is
   written as $g_N = (x_{N-1} - x_N) / \alpha_N$ without $B$, whereas  (line
   152) and Section 4 (line 752) write $g_N = B(x_{N-1} - x_N) / \alpha_N$. On $\mathbb{R}^2$ with
   $B = \mathrm{diag}(1/4, 1)$,
   `Papers.arxiv_2301_03175.conjecture_unweighted_subgradient_counterexample` shows
   $(x_0 - x_1) / \alpha_1$ violates both $\partial f(x_1)$ membership and the dual-norm bound,
   while `Papers.arxiv_2301_03175.ppa_weighted_subgradient_mem_and_norm_le` proves both for
   $B(x_{N-1} - x_N) / \alpha_N$.
2. In Section 4, Case (ii) ($2 \le s \le N - 1$, line 659), the fourth sum-of-squares term writes
   $\|\alpha_{k+2:N} x_k - \alpha_{k+1:N} x_{k+1}\|^2$ with an unbound index $k$ instead of $s$;
   `Papers.arxiv_2301_03175.lagrangianA3_sos_mid_wrong_index_counterexample` shows that $k = 1$
   disagrees with $A_3$ on a PPA trajectory with $N = 3$ and $s = 2$, whereas
   `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_mid` proves equality at $k = s$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_03175

open Set Topology Optimization.ProxMoreau
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

/-! ### Radius-Scaled and $B$-Weighted Performance Estimation Bounds -/

section RadiusScaledPEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma subgradient_norm_le_div_stepSum_of_pos
    {α : ℕ → ℝ} {N : ℕ} {R : ℝ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hR : 0 < R) (hx0 : ‖x 0‖ ≤ R) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ≤ R / stepSum α 1 N := by
  have hR_ne : R ≠ 0 := hR.ne'
  let x' : ℕ → H := fun i ↦ R⁻¹ • x i
  let fVal' : ℕ → ℝ := fun i ↦ (R ^ 2)⁻¹ * fVal i
  have hx0_unit : ‖x' 0‖ ^ 2 ≤ 1 := by
    have hle : ‖x' 0‖ ≤ 1 := by
      dsimp only [x']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
      exact hx0
    nlinarith [norm_nonneg (x' 0)]
  have hfN' : 0 ≤ fVal' N := mul_nonneg (inv_nonneg.mpr (sq_nonneg R)) hfN
  have hinner_scale (i : ℕ) (v : H) :
      ⟪(α i)⁻¹ • (x' (i - 1) - x' i), R⁻¹ • v⟫_ℝ =
        (R ^ 2)⁻¹ * ⟪(α i)⁻¹ • (x (i - 1) - x i), v⟫_ℝ := by
    dsimp only [x']
    rw [← smul_sub, smul_comm (α i)⁻¹ R⁻¹, real_inner_smul_left, real_inner_smul_right]; field_simp
  have hOpt' : ∀ i ∈ Finset.Icc 1 N,
      fVal' i + ⟪(α i)⁻¹ • (x' (i - 1) - x' i), -x' i⟫_ℝ ≤ 0 := fun i hi ↦ by
    rw [show -x' i = R⁻¹ • (-x i) by dsimp only [x']; rw [smul_neg], hinner_scale]
    dsimp only [fVal']; rw [← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg R)) (hOpt i hi)
  have hInterp' : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal' i + ⟪(α i)⁻¹ • (x' (i - 1) - x' i), x' j - x' i⟫_ℝ ≤ fVal' j := fun i hi j hj hij ↦ by
    rw [show x' j - x' i = R⁻¹ • (x j - x i) by dsimp only [x']; rw [smul_sub], hinner_scale]
    dsimp only [fVal']; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hInterp i hi j hj hij) (inv_nonneg.mpr (sq_nonneg R))
  have hunit := unit_radius_subgradient_norm_le hN hα hx0_unit hfN' hOpt' hInterp'
  have hnorm_scale :
      ‖(α N)⁻¹ • (x' (N - 1) - x' N)‖ = R⁻¹ * ‖(α N)⁻¹ • (x (N - 1) - x N)‖ := by
    dsimp only [x']
    rw [← smul_sub, smul_comm (α N)⁻¹ R⁻¹, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
  rwa [hnorm_scale, inv_mul_le_iff₀ hR, mul_one_div] at hunit

/-- **Radius-scaled subgradient norm bound on a real inner product space.** For any horizon
$N \ge 1$, positive step sizes $\alpha_k > 0$ on $[1, N]$, initial bound $\|x_0\| \le R$, terminal
nonnegativity $0 \le f_N$, and convex subgradient interpolation inequalities at the iterates, the
final step vector satisfies $\|\alpha_N^{-1}(x_{N-1} - x_N)\| \le R / \alpha_{1:N}$. -/
theorem subgradient_norm_le_div_stepSum
    {α : ℕ → ℝ} {N : ℕ} {R : ℝ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : ‖x 0‖ ≤ R) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ≤ R / stepSum α 1 N := by
  rcases eq_or_lt_of_le ((norm_nonneg (x 0)).trans hx0) with rfl | hRpos
  · rw [zero_div]; by_contra! hg_pos
    have hS : 0 < stepSum α 1 N := stepSum_pos hN hα
    let ε : ℝ := ‖(α N)⁻¹ • (x (N - 1) - x N)‖ * stepSum α 1 N / 2
    have hε : 0 < ε := by positivity
    have hle := subgradient_norm_le_div_stepSum_of_pos hN hα hε (hx0.trans hε.le) hfN hOpt hInterp
    have hε_div : ε / stepSum α 1 N = ‖(α N)⁻¹ • (x (N - 1) - x N)‖ / 2 := by
      dsimp only [ε]; have := hS.ne'; field_simp
    linarith
  · exact subgradient_norm_le_div_stepSum_of_pos hN hα hRpos hx0 hfN hOpt hInterp

/-- Squared form $\|\alpha_N^{-1}(x_{N-1} - x_N)\|^2 \le R^2 / \alpha_{1:N}^2$ of
`subgradient_norm_le_div_stepSum` under the quadratic radius constraint $\|x_0\|^2 \le R^2$. -/
theorem subgradient_norm_sq_le_div_stepSum_sq
    {α : ℕ → ℝ} {N : ℕ} {R : ℝ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : ‖x 0‖ ^ 2 ≤ R ^ 2) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 ≤ R ^ 2 / (stepSum α 1 N) ^ 2 := by
  have hx0_abs : ‖x 0‖ ≤ |R| := by
    have hsq : ‖x 0‖ ^ 2 ≤ |R| ^ 2 := by simpa only [sq_abs] using hx0
    exact (abs_le_of_sq_le_sq' hsq (abs_nonneg R)).2
  have hle := subgradient_norm_le_div_stepSum hN hα hx0_abs hfN hOpt hInterp
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa only [div_pow, sq_abs] using hpow

end RadiusScaledPEP

section WeightedPEPAndPPA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_inner_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (u v : EuclideanSpace ℝ ι) :
    ⟪B.toEuclideanLin u, v⟫_ℝ =
      ⟪(CFC.sqrt B).toEuclideanLin u, (CFC.sqrt B).toEuclideanLin v⟫_ℝ := by
  conv_lhs =>
    rw [← inv_sqrt_toEuclideanLin_sqrt hB u, ← inv_sqrt_toEuclideanLin_sqrt hB v]
  exact inner_toEuclideanLin_inv_sqrt hB _ _

private lemma weightedNorm_inv_smul_toEuclideanLin_eq_norm_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (c : ℝ) (z : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B⁻¹ (c • B.toEuclideanLin z) =
      ‖c • (CFC.sqrt B).toEuclideanLin z‖ := by
  rw [← LinearMap.map_smul, weightedNorm_inv_toEuclideanLin hB,
    weightedNorm_eq_norm_sqrt hB.posSemidef, LinearMap.map_smul]

/-- **Isometric correspondence between the $B$-weighted and standard Euclidean performance
estimation problems.** Under $\tilde{x}_i = B^{-1/2} x_i$ (i.e., $x_i = B^{1/2} \tilde{x}_i$),
a tuple $(f, \tilde{x})$ satisfies the $B$-weighted quadratic PEP constraints if and only if
$(f, B^{1/2} \tilde{x})$ satisfies the standard Euclidean quadratic PEP constraints, with equal
squared dual-norm objective value. -/
theorem weighted_pep_iff_standard_pep {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (α : ℕ → ℝ) (N : ℕ) (R : ℝ) (fVal : ℕ → ℝ) (xTilde : ℕ → EuclideanSpace ℝ ι) :
    let x : ℕ → EuclideanSpace ℝ ι := fun i ↦ (CFC.sqrt B).toEuclideanLin (xTilde i)
    Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (xTilde (N - 1) - xTilde N)) ^ 2 =
        ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 ∧
      ((Matrix.weightedNorm B (xTilde 0) ^ 2 ≤ R ^ 2 ∧
          (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
          (∀ i ∈ Finset.Icc 1 N,
            fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), -xTilde i⟫_ℝ ≤ 0) ∧
          (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
            fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i),
              xTilde j - xTilde i⟫_ℝ ≤ fVal j)) ↔
        (‖x 0‖ ^ 2 ≤ R ^ 2 ∧
          (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
          (∀ i ∈ Finset.Icc 1 N,
            fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0) ∧
          (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
            fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j))) := by
  intro x
  have hobj : Matrix.weightedNorm B⁻¹
      ((α N)⁻¹ • B.toEuclideanLin (xTilde (N - 1) - xTilde N)) ^ 2 =
      ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 := by
    rw [weightedNorm_inv_smul_toEuclideanLin_eq_norm_sqrt hB, map_sub]
  have hx0 : Matrix.weightedNorm B (xTilde 0) ^ 2 = ‖x 0‖ ^ 2 := by
    rw [weightedNorm_eq_norm_sqrt hB.posSemidef]
  have hinner (i : ℕ) (v : EuclideanSpace ℝ ι) :
      ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), v⟫_ℝ =
        ⟪(α i)⁻¹ • (x (i - 1) - x i), (CFC.sqrt B).toEuclideanLin v⟫_ℝ := by
    rw [real_inner_smul_left, inner_toEuclideanLin_eq_inner_sqrt hB, map_sub,
      ← real_inner_smul_left]
  refine ⟨hobj, ?_⟩
  rw [hx0]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun i _ ↦ ?_
    rw [hinner, map_neg]
  · refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ imp_congr_right fun _ ↦ ?_
    rw [hinner, map_sub]

/-- **$B$-weighted performance estimation bound.** For positive-definite `B`, horizon $N \ge 1$,
positive step sizes on $[1, N]$, weighted initial bound $\|x_0\|_B \le R$, terminal nonnegativity
$0 \le f_N$, and $B$-weighted subgradient interpolation inequalities, the final step vector
satisfies $\|\alpha_N^{-1} B(x_{N-1} - x_N)\|_{B^{-1}} \le R / \alpha_{1:N}$. -/
theorem weighted_subgradient_norm_le_div_stepSum {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {α : ℕ → ℝ} {N : ℕ} {R : ℝ} {fVal : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : Matrix.weightedNorm B (x 0) ≤ R) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N,
      fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N)) ≤
      R / stepSum α 1 N := by
  let y : ℕ → EuclideanSpace ℝ ι := fun i ↦ (CFC.sqrt B).toEuclideanLin (x i)
  have hy0 : ‖y 0‖ ≤ R := by rwa [← weightedNorm_eq_norm_sqrt hB.posSemidef]
  have hinner (i : ℕ) (v : EuclideanSpace ℝ ι) :
      ⟪(α i)⁻¹ • (y (i - 1) - y i), (CFC.sqrt B).toEuclideanLin v⟫_ℝ =
        ⟪(α i)⁻¹ • B.toEuclideanLin (x (i - 1) - x i), v⟫_ℝ := by
    dsimp only [y]
    rw [← map_sub, real_inner_smul_left, ← inner_toEuclideanLin_eq_inner_sqrt hB,
      ← real_inner_smul_left]
  have hOpt' : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (y (i - 1) - y i), -y i⟫_ℝ ≤ 0 :=
    fun i hi ↦ by
      rw [show -y i = (CFC.sqrt B).toEuclideanLin (-x i) by dsimp only [y]; rw [map_neg], hinner]
      exact hOpt i hi
  have hInterp' : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (y (i - 1) - y i), y j - y i⟫_ℝ ≤ fVal j := fun i hi j hj hij ↦ by
    rw [show y j - y i = (CFC.sqrt B).toEuclideanLin (x j - x i) by dsimp only [y]; rw [map_sub],
      hinner]
    exact hInterp i hi j hj hij
  rw [weightedNorm_inv_smul_toEuclideanLin_eq_norm_sqrt hB, map_sub]
  exact subgradient_norm_le_div_stepSum hN hα hy0 hfN hOpt' hInterp'

/-- **Tight $B$-weighted subgradient-norm convergence rate of the PPA** on `EuclideanSpace ℝ ι`:
for any positive-definite matrix `B`, closed proper convex functional `f`, positive step sizes
`α i > 0` (`i ≥ 1`), PPA trajectory `x`, global minimizer `xStar`, and initial iterate bound
`Matrix.weightedNorm B (x 0 - xStar) ≤ R`, step `N ≥ 1` produces the subgradient
`g_N = (α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N) ∈ ∂f(x N)` with dual weighted norm at most
`R / ∑ i ∈ Finset.Icc 1 N, α i`. -/
theorem IsPPASeq.weighted_subgradient_mem_and_norm_le {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (x N) ∧
      Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N)) ≤
        R / ∑ i ∈ Finset.Icc 1 N, α i := by
  have hg (i : ℕ) (hi : 1 ≤ i) := ppa_subgradient_mem hB hf hα hx hi
  refine ⟨hg N hN, ?_⟩
  have hStar_top : f xStar ≠ ⊤ := apply_ne_top_of_isMinOn hf.isProper hxStar
  have hStar_bot : f xStar ≠ ⊥ := hf.ne_bot xStar
  have hαIcc : ∀ k ∈ Finset.Icc 1 N, 0 < α k := fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1
  let z : ℕ → EuclideanSpace ℝ ι := fun i ↦ x i - xStar
  let fVal : ℕ → ℝ := fun i ↦ (f (x i)).toReal - (f xStar).toReal
  have hz_diff (i : ℕ) : z (i - 1) - z i = x (i - 1) - x i := by dsimp only [z]; abel
  have hfN : 0 ≤ fVal N := by
    have hmin : f xStar ≤ f (x N) := isMinOn_univ_iff.mp hxStar (x N)
    rw [← EReal.coe_toReal hStar_top hStar_bot,
      ← EReal.coe_toReal (apply_isPPASeq_ne_top hB hf hα hx hN)
        (apply_isPPASeq_ne_bot hB hf hα hx hN), EReal.coe_le_coe_iff] at hmin
    dsimp only [fVal]; linarith
  have hOpt : ∀ i ∈ Finset.Icc 1 N,
      fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (z (i - 1) - z i), -z i⟫_ℝ ≤ 0 := fun i hi ↦ by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ ι)) (hg i (Finset.mem_Icc.mp hi).1) hStar_top
    rw [innerₗ_apply_apply, real_inner_comm] at hsub
    rw [hz_diff, show -z i = xStar - x i by dsimp only [z]; abel]; dsimp only [fVal]; linarith
  have hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (z (i - 1) - z i), z j - z i⟫_ℝ ≤ fVal j :=
    fun i hi j hj _ ↦ by
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ ι)) (hg i (Finset.mem_Icc.mp hi).1)
        (apply_isPPASeq_ne_top hB hf hα hx (Finset.mem_Icc.mp hj).1)
      rw [innerₗ_apply_apply, real_inner_comm] at hsub
      rw [hz_diff, show z j - z i = x j - x i by dsimp only [z]; abel]; dsimp only [fVal]; linarith
  have hbound := weighted_subgradient_norm_le_div_stepSum hB hN hαIcc hx₀ hfN hOpt hInterp
  rwa [hz_diff, stepSum_def] at hbound

/-- Standard Euclidean (`B = 1`) specialization of `IsPPASeq.weighted_subgradient_mem_and_norm_le`
on `EuclideanSpace ℝ ι`. -/
theorem IsPPASeq.subgradient_mem_and_norm_le
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq (1 : Matrix ι ι ℝ) f α x) {xStar : EuclideanSpace ℝ ι}
    (hxStar : IsMinOn f univ xStar) {R : ℝ} (hx₀ : ‖x 0 - xStar‖ ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (α N)⁻¹ • (x (N - 1) - x N) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (x N) ∧
      ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ≤ R / ∑ i ∈ Finset.Icc 1 N, α i := by
  have hx₀' : Matrix.weightedNorm (1 : Matrix ι ι ℝ) (x 0 - xStar) ≤ R := by
    rwa [Matrix.weightedNorm_one]
  have h := hx.weighted_subgradient_mem_and_norm_le Matrix.PosDef.one hf hα hxStar hx₀' hN
  have hone (z : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin z = z := by
    simp [Matrix.toEuclideanLin]
  rwa [hone, weightedNorm_inv_one] at h

end WeightedPEPAndPPA

/-! ### Main Convergence Theorems on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) -/

section EuclideanConvergence

/-- **Tight subgradient-norm convergence rate of the proximal point algorithm under the standard
Euclidean norm.** Let `α` be a sequence of positive step sizes (`α i > 0` for `i ≥ 1`) and `x` any
sequence generated by the standard PPA (`B = 1`) on `f ∈ ℱ_{0,∞}(ℝ^n)`. If `xStar` globally
minimizes `f` and `‖x 0 - xStar‖ ≤ R`, then for every step `N ≥ 1`, the vector
`g_N = (α N)⁻¹ • (x (N - 1) - x N)` belongs to `∂f(x N)` and satisfies
`‖g_N‖ ≤ R / ∑ i ∈ Finset.Icc 1 N, α i`. -/
theorem ppa_subgradient_mem_and_norm_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsPPASeq 1 f α x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : ‖x 0 - xStar‖ ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (α N)⁻¹ • (x (N - 1) - x N) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N) ∧
      ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ≤ R / ∑ i ∈ Finset.Icc 1 N, α i :=
  hx.subgradient_mem_and_norm_le hf hα hxStar hx₀ hN

/-- Existential subgradient form of `ppa_subgradient_mem_and_norm_le` on `EuclideanSpace ℝ (Fin n)`:
at every PPA iterate `x N` (`N ≥ 1`), there exists `gN ∈ ∂f(x N)` with
`‖gN‖ ≤ R / ∑ i ∈ Finset.Icc 1 N, α i`. -/
theorem exists_subgradient_norm_le_ppa {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsPPASeq 1 f α x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : ‖x 0 - xStar‖ ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    ∃ gN ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N),
      ‖gN‖ ≤ R / ∑ i ∈ Finset.Icc 1 N, α i :=
  ⟨(α N)⁻¹ • (x (N - 1) - x N), ppa_subgradient_mem_and_norm_le hf hα hx hxStar hx₀ hN⟩

/-- Direct `ppaIter 1 f α x₀` specialization of `ppa_subgradient_mem_and_norm_le` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ppaIter_subgradient_mem_and_norm_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : ‖x₀ - xStar‖ ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (α N)⁻¹ • (ppaIter 1 f α x₀ (N - 1) - ppaIter 1 f α x₀ N) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (ppaIter 1 f α x₀ N) ∧
      ‖(α N)⁻¹ • (ppaIter 1 f α x₀ (N - 1) - ppaIter 1 f α x₀ N)‖ ≤
        R / ∑ i ∈ Finset.Icc 1 N, α i :=
  ppa_subgradient_mem_and_norm_le hf hα (isPPASeq_ppaIter Matrix.PosDef.one hf hα x₀) hxStar
    (by rwa [ppaIter_zero]) hN

/-- **Tight subgradient-norm convergence rate of the $B$-weighted proximal point algorithm.** Let
`B` be a symmetric positive-definite $n \times n$ real matrix, `α` a sequence of positive step sizes
(`α i > 0` for `i ≥ 1`), and `x` any sequence generated by the $B$-weighted PPA on
`f ∈ ℱ_{0,∞}(ℝ^n)`. If `xStar` globally minimizes `f` and `Matrix.weightedNorm B (x 0 - xStar) ≤ R`,
then for every step `N ≥ 1`, `g_N = (α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N)` belongs to
`∂f(x N)` and satisfies `Matrix.weightedNorm B⁻¹ g_N ≤ R / ∑ i ∈ Finset.Icc 1 N, α i`. -/
theorem ppa_weighted_subgradient_mem_and_norm_le {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsPPASeq B f α x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N) ∧
      Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N)) ≤
        R / ∑ i ∈ Finset.Icc 1 N, α i :=
  hx.weighted_subgradient_mem_and_norm_le hB hf hα hxStar hx₀ hN

/-- Existential subgradient form of `ppa_weighted_subgradient_mem_and_norm_le` on
`EuclideanSpace ℝ (Fin n)`: at every $B$-weighted PPA iterate `x N` (`N ≥ 1`), there exists
`gN ∈ ∂f(x N)` with `Matrix.weightedNorm B⁻¹ gN ≤ R / ∑ i ∈ Finset.Icc 1 N, α i`. -/
theorem exists_weighted_subgradient_norm_le_ppa {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsPPASeq B f α x)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    ∃ gN ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N),
      Matrix.weightedNorm B⁻¹ gN ≤ R / ∑ i ∈ Finset.Icc 1 N, α i :=
  ⟨(α N)⁻¹ • B.toEuclideanLin (x (N - 1) - x N),
    ppa_weighted_subgradient_mem_and_norm_le hB hf hα hx hxStar hx₀ hN⟩

/-- Direct `ppaIter B f α x₀` specialization of `ppa_weighted_subgradient_mem_and_norm_le` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ppaIter_weighted_subgradient_mem_and_norm_le {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x₀ - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (α N)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ (N - 1) - ppaIter B f α x₀ N) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (ppaIter B f α x₀ N) ∧
      Matrix.weightedNorm B⁻¹
          ((α N)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ (N - 1) - ppaIter B f α x₀ N)) ≤
        R / ∑ i ∈ Finset.Icc 1 N, α i :=
  ppa_weighted_subgradient_mem_and_norm_le hB hf hα (isPPASeq_ppaIter hB hf hα x₀) hxStar
    (by rwa [ppaIter_zero]) hN

end EuclideanConvergence

/-! ### Exact Tightness of the Subgradient Norm Bound -/

section Tightness

private lemma ppaIter_rank_one_seminorm_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {u : EuclideanSpace ℝ (Fin n)} (hu : Matrix.weightedNorm B u = 1)
    {R : ℝ} (hR : 0 ≤ R) {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {N : ℕ} (hN : 1 ≤ N) :
    let SN : ℝ := ∑ i ∈ Finset.Icc 1 N, α i
    let v : EuclideanSpace ℝ (Fin n) := B.toEuclideanLin u
    let φ : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ (((R / SN) * |⟪x, v⟫_ℝ| : ℝ) : EReal)
    let x₀ : EuclideanSpace ℝ (Fin n) := (-R) • u
    IsClosedProperConvex φ ∧ IsMinOn φ univ 0 ∧
      Matrix.weightedNorm B (x₀ - 0) = R ∧
      ppaIter B φ α x₀ N = 0 ∧
      Matrix.weightedNorm B⁻¹
        ((α N)⁻¹ • B.toEuclideanLin (ppaIter B φ α x₀ (N - 1) - ppaIter B φ α x₀ N)) = R / SN := by
  intro SN v φ x₀
  let c : ℝ := R / SN
  have hαIcc : ∀ k ∈ Finset.Icc 1 N, 0 < α k := fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1
  have hSN_eq : SN = stepSum α 1 N := (stepSum_def α 1 N).symm
  have hSN_pos : 0 < SN := by rw [hSN_eq]; exact stepSum_pos hN hαIcc
  have hc_nonneg : 0 ≤ c := div_nonneg hR hSN_pos.le
  have huv : ⟪u, v⟫_ℝ = 1 := by
    dsimp only [v]; rw [← Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef u, hu, one_pow]
  have hv_dual : Matrix.weightedNorm B⁻¹ v = 1 := by
    dsimp only [v]; rw [weightedNorm_inv_toEuclideanLin hB, hu]
  have hφ_cpc : IsClosedProperConvex φ := by
    rw [isClosedProperConvex_iff]
    refine ⟨TauCeti.isProper_coe _, ?_,
      (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_abs.comp (continuous_id.inner continuous_const)))
        ).lowerSemicontinuous⟩
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a₁ a₂ ha₁ ha₂ _
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_le_coe_iff, φ] at h₁ h₂ ⊢
    have habs : |⟪a₁ • x₁ + a₂ • x₂, v⟫_ℝ| ≤ a₁ * |⟪x₁, v⟫_ℝ| + a₂ * |⟪x₂, v⟫_ℝ| := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂])
    have ht1 := mul_le_mul_of_nonneg_left h₁ ha₁
    have ht2 := mul_le_mul_of_nonneg_left h₂ ha₂
    have hc_le := mul_le_mul_of_nonneg_left habs hc_nonneg
    dsimp only [c] at hc_le
    linarith
  have hmin0 : IsMinOn φ univ 0 := by
    rw [isMinOn_univ_iff]; intro x
    simp only [φ, EReal.coe_le_coe_iff, inner_zero_left, abs_zero, mul_zero]
    exact mul_nonneg hc_nonneg (abs_nonneg _)
  have hx₀_norm : Matrix.weightedNorm B (x₀ - 0) = R := by
    dsimp only [x₀]; rw [sub_zero, Matrix.weightedNorm_smul, abs_neg, abs_of_nonneg hR, hu, mul_one]
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (-(c * stepSum α (k + 1) N)) • u
  have hy_step (k : ℕ) (hk : k + 1 ≤ N) :
      (α (k + 1))⁻¹ • B.toEuclideanLin (y k - y (k + 1)) = (-c) • v := by
    have hsp := stepSum_eq_add_stepSum_succ (α := α) hk
    have hα_ne : α (k + 1) ≠ 0 := (hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).ne'
    dsimp only [y, v]; rw [← sub_smul, LinearMap.map_smul, smul_smul, hsp]
    congr 1; field_simp; ring
  have hy_iter : ∀ k ≤ N, ppaIter B φ α x₀ k = y k := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [x₀, y, c]; rw [ppaIter_zero, zero_add, ← hSN_eq, div_mul_cancel₀ _ hSN_pos.ne']
    | succ k ih =>
      rw [ppaIter_succ, ih (Nat.le_of_succ_le hk)]
      symm
      rw [eq_scaledWeightedProx_iff_mem_subdifferential hB hφ_cpc
        (hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k))), hy_step k hk,
        TauCeti.mem_subdifferential_coe_iff]
      intro z
      have hs_nonneg : 0 ≤ stepSum α (k + 2) N :=
        stepSum_nonneg fun j hj ↦ (hα j (by simp only [Finset.mem_Icc] at hj; omega)).le
      have hy_nonpos : ⟪y (k + 1), v⟫_ℝ ≤ 0 := by
        dsimp only [y]; rw [real_inner_smul_left, huv, mul_one]
        exact neg_nonpos.mpr (mul_nonneg hc_nonneg hs_nonneg)
      rw [innerₗ_apply_apply, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
        abs_of_nonpos hy_nonpos]
      have habs : -⟪z, v⟫_ℝ ≤ |⟪z, v⟫_ℝ| := neg_le_abs _
      dsimp only [c] at *; nlinarith
  have hyN : ppaIter B φ α x₀ N = 0 := by
    rw [hy_iter N le_rfl]; dsimp only [y]
    rw [stepSum_of_gt (Nat.lt_succ_self N), mul_zero, neg_zero, zero_smul]
  have hnorm_final :
      Matrix.weightedNorm B⁻¹
        ((α N)⁻¹ • B.toEuclideanLin (ppaIter B φ α x₀ (N - 1) - ppaIter B φ α x₀ N)) = R / SN := by
    rw [hy_iter (N - 1) (by omega), hy_iter N le_rfl]
    have hstepN : (α N)⁻¹ • B.toEuclideanLin (y (N - 1) - y N) = (-c) • v := by
      simpa only [Nat.sub_add_cancel hN] using hy_step (N - 1) (by omega)
    rw [hstepN, Matrix.weightedNorm_smul, abs_neg, abs_of_nonneg hc_nonneg, hv_dual, mul_one]
  exact ⟨hφ_cpc, hmin0, hx₀_norm, hyN, hnorm_final⟩

/-- **Exact one-dimensional tightness of the $R / \sum_{i=1}^N \alpha_i$ subgradient-norm PPA
bound.** On `EuclideanSpace ℝ (Fin 1)` with metric `B = Matrix.diagonal (fun _ ↦ b)` (`b > 0`),
radius `R ≥ 0`, positive step sizes `α`, horizon `N ≥ 1`, $\ell_1$-shaped objective
`f x = ((R * Matrix.weightedNorm B x / ∑ i ∈ Finset.Icc 1 N, α i : ℝ) : EReal)`, optimal point `0`,
and starting point `x₀ = WithLp.toLp 2 (fun _ ↦ -R / √b)`, the $N$-th PPA iterate reaches `0` and
attains exact equality `Matrix.weightedNorm B⁻¹ g_N = R / ∑ i ∈ Finset.Icc 1 N, α i` for
`g_N = (α N)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ (N - 1) - ppaIter B f α x₀ N)`. -/
theorem ppaIter_weighted_subgradient_norm_eq_fin_one {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {N : ℕ} (hN : 1 ≤ N) :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ b)
    let SN : ℝ := ∑ i ∈ Finset.Icc 1 N, α i
    let f : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun x ↦ ((R * Matrix.weightedNorm B x / SN : ℝ) : EReal)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -R / √b)
    B.PosDef ∧ IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
      Matrix.weightedNorm B (x₀ - 0) = R ∧
      ppaIter B f α x₀ N = 0 ∧
      Matrix.weightedNorm B⁻¹
        ((α N)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ (N - 1) - ppaIter B f α x₀ N)) = R / SN := by
  intro B SN f x₀
  have hB : B.PosDef := Matrix.PosDef.diagonal fun _ ↦ hb
  have hsqrt_pos : 0 < √b := Real.sqrt_pos.mpr hb
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / √b)
  have hwn (x : EuclideanSpace ℝ (Fin 1)) : Matrix.weightedNorm B x = √b * |x 0| := by
    rw [Matrix.weightedNorm_def]
    have hinner : ⟪x, B.toEuclideanLin x⟫_ℝ = b * (x 0) ^ 2 := by
      simp only [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_one,
        Matrix.mulVec_diagonal]
      ring
    rw [hinner, Real.sqrt_mul hb.le, Real.sqrt_sq_eq_abs]
  have hu : Matrix.weightedNorm B u = 1 := by
    rw [hwn]
    have hu0 : u 0 = 1 / √b := rfl
    rw [hu0, abs_of_pos (div_pos zero_lt_one hsqrt_pos), mul_one_div_cancel hsqrt_pos.ne']
  have hf_eq : f = fun x ↦ (((R / SN) * |⟪x, B.toEuclideanLin u⟫_ℝ| : ℝ) : EReal) := by
    ext x
    dsimp only [f]
    rw [hwn]
    have hxu : ⟪x, B.toEuclideanLin u⟫_ℝ = √b * x 0 := by
      have hu0 : u 0 = 1 / √b := rfl
      simp only [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_one,
        Matrix.mulVec_diagonal]
      change b * u 0 * x 0 = √b * x 0
      rw [hu0]
      have hne : √b ≠ 0 := hsqrt_pos.ne'
      field_simp
      rw [Real.sq_sqrt hb.le]
    rw [hxu, abs_mul, abs_of_pos hsqrt_pos]
    congr 1
    ring
  have hx₀_eq : x₀ = (-R) • u := by
    ext i; fin_cases i; change -R / √b = -R * (1 / √b); ring
  have hgen := ppaIter_rank_one_seminorm_eq hB hu hR hα hN
  dsimp only at hgen
  rw [hf_eq, hx₀_eq]
  exact ⟨hB, hgen⟩

/-- **Tightness of the $B$-weighted subgradient-norm PPA bound in arbitrary dimension $n \ge 1$.**
For any dimension `n ≥ 1`, any positive-definite matrix `B : Matrix (Fin n) (Fin n) ℝ`, any radius
`R ≥ 0`, any positive step sizes `α`, and any horizon `N ≥ 1`, there exist a closed proper convex
functional `f : EuclideanSpace ℝ (Fin n) → EReal` minimized at `0` and an initial iterate `x₀` with
`Matrix.weightedNorm B (x₀ - 0) = R` attaining exact equality `Matrix.weightedNorm B⁻¹ g_N = R /
∑ i ∈ Finset.Icc 1 N, α i` for `g_N = (α N)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ (N - 1) -
ppaIter B f α x₀ N)`. -/
theorem exists_ppaIter_weighted_subgradient_norm_eq {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) {R : ℝ} (hR : 0 ≤ R)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → EReal) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
      Matrix.weightedNorm B (x₀ - 0) = R ∧
      Matrix.weightedNorm B⁻¹
        ((α N)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ (N - 1) - ppaIter B f α x₀ N)) =
        R / ∑ i ∈ Finset.Icc 1 N, α i := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let u : EuclideanSpace ℝ (Fin n) := (CFC.sqrt B)⁻¹.toEuclideanLin e
  have hu : Matrix.weightedNorm B u = 1 := by
    dsimp only [u]
    rw [weightedNorm_eq_norm_sqrt hB.posSemidef, sqrt_toEuclideanLin_inv_sqrt hB, he]
  have hgen := ppaIter_rank_one_seminorm_eq hB hu hR hα hN
  dsimp only at hgen
  exact ⟨_, _, hgen.1, hgen.2.1, hgen.2.2.1, hgen.2.2.2.2⟩

end Tightness

/-! ### Non-Diagonal `Fin 2` Witness and Source-Discrepancy Counterexamples -/

section WitnessesAndCounterexamples

private lemma euclidean_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma isClosedProperConvex_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsClosedProperConvex (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have heq : (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext x; congr 1; ring
  exact heq ▸ Optimization.ProxMoreau.isClosedProperConvex_half_norm_sq

private lemma isMinOn_half_norm_sq_zero {E : Type*} [NormedAddCommGroup E] :
    IsMinOn (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) univ 0 := by
  rw [isMinOn_univ_iff]
  intro x
  rw [EReal.coe_le_coe_iff, norm_zero]
  have : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by positivity
  linarith

private lemma self_mem_subdifferential_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : E) :
    y ∈ TauCeti.subdifferential (innerₗ E)
      (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  have hsq : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  linarith

private lemma separator_three_eq_two {α : ℕ → ℝ} (hα_def : α = fun i ↦ if i = 3 then 3 else 2) :
    (∀ i, 1 ≤ i → 0 < α i) ∧ separator α 3 = 2 ∧
      stepSum α 1 1 = 2 ∧ stepSum α 1 2 = 4 ∧ stepSum α 1 3 = 7 ∧
      stepSum α 2 3 = 5 ∧ stepSum α 3 3 = 3 := by
  have hα : ∀ i, 1 ≤ i → 0 < α i := by
    intro i _; rw [hα_def]; dsimp only; split_ifs <;> norm_num
  have hs11 : stepSum α 1 1 = 2 := by rw [stepSum_self, hα_def]; norm_num
  have hs12 : stepSum α 1 2 = 4 := by
    rw [stepSum_succ_right (by decide : 1 ≤ 1 + 1), hs11, hα_def]; norm_num
  have hs13 : stepSum α 1 3 = 7 := by
    rw [stepSum_succ_right (by decide : 1 ≤ 2 + 1), hs12, hα_def]; norm_num
  have hs23 : stepSum α 2 3 = 5 := by
    rw [stepSum_succ_right (by decide : 2 ≤ 2 + 1), stepSum_self, hα_def]; norm_num
  have hs33 : stepSum α 3 3 = 3 := by rw [stepSum_self, hα_def]; norm_num
  have hsep : separator α 3 = 2 := by
    symm
    rw [eq_separator_iff_of_pos (by decide : 1 ≤ 3) hα, isSeparator_iff]
    refine ⟨by decide, ?_, ?_⟩ <;> linarith
  exact ⟨hα, hsep, hs11, hs12, hs13, hs23, hs33⟩

/-- **Intended-domain two-dimensional non-diagonal nonsmooth PPA witness.** On
`EuclideanSpace ℝ (Fin 2)` with the non-diagonal positive-definite metric
`B = Matrix.of ![![2, 1], ![1, 2]]`, nonsmooth $\ell_1$ objective `f x = |x 0| + |x 1|`,
non-constant positive step sizes `α 1 = 2, α 2 = 2, α 3 = 3` (whose separator over `N = 3` lies
strictly in the interior at `separator α 3 = 2`), initial iterate `x₀ = ![1, -1]`, and radius
`R = 2`, all hypotheses and conclusions of `ppaIter_weighted_subgradient_mem_and_norm_le` hold
jointly. -/
theorem exists_fin_two_nondiag_ppa_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((|x 0| + |x 1| : ℝ) : EReal)
    let α : ℕ → ℝ := fun i ↦ if i = 3 then 3 else 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let R : ℝ := 2
    B.PosDef ∧ ¬ B.IsDiag ∧ IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
      Matrix.weightedNorm B (x₀ - 0) ≤ R ∧ separator α 3 = 2 ∧
      (α 3)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ 2 - ppaIter B f α x₀ 3) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f (ppaIter B f α x₀ 3) ∧
      Matrix.weightedNorm B⁻¹
          ((α 3)⁻¹ • B.toEuclideanLin (ppaIter B f α x₀ 2 - ppaIter B f α x₀ 3)) ≤
        R / ∑ i ∈ Finset.Icc 1 3, α i := by
  intro B f α x₀ R
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v hv ↦ ?_⟩
    have hquad : star v ⬝ᵥ B *ᵥ v = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0
      exact hv (funext fun i ↦ by fin_cases i; exacts [h0.1, h0.2])
    rcases hne with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  have hnot_diag : ¬ B.IsDiag := fun hd ↦ by
    have h01 : B 0 1 = 0 := hd (by decide : (0 : Fin 2) ≠ 1)
    change (1 : ℝ) = 0 at h01
    norm_num at h01
  have hf : IsClosedProperConvex f := by
    have heq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((∑ i : Fin 2, |x i| : ℝ) : EReal) := by
      ext x; dsimp only [f]; congr 1; exact (Fin.sum_univ_two fun i ↦ |x i|).symm
    exact heq ▸ Optimization.ProxMoreau.isClosedProperConvex_l1Norm
  have hmin : IsMinOn f univ 0 := by
    rw [isMinOn_univ_iff]; intro x
    simp only [f, EReal.coe_le_coe_iff, PiLp.zero_apply, abs_zero, add_zero]; positivity
  have hx₀ : Matrix.weightedNorm B (x₀ - 0) ≤ R := by
    rw [sub_zero, Matrix.weightedNorm_def]
    have hinner : ⟪x₀, B.toEuclideanLin x₀⟫_ℝ = 2 := by
      simp only [B, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Pi.star_apply, star_trivial, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hinner]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨hα, hsep, -⟩ := separator_three_eq_two (α := α) rfl
  have hppa := ppaIter_weighted_subgradient_mem_and_norm_le hB hf hα hmin hx₀ (by decide : 1 ≤ 3)
  exact ⟨hB, hnot_diag, hf, hmin, hx₀, hsep, hppa.1, hppa.2⟩

/-- **Counterexample to omitting the metric matrix `B` in the weighted PPA subgradient formula.**
On `EuclideanSpace ℝ (Fin 2)` with positive-definite metric `B = Matrix.diagonal ![1 / 4, 1]`,
closed proper convex objective `f x = (1 / 2) * ‖x‖ ^ 2` minimized at `0`, unit step sizes
`α = fun _ ↦ 1`, and starting point `x₀ = ![-2, 0]` satisfying
`Matrix.weightedNorm B (x 0 - 0) ≤ 1`, the PPA sequence `x = ppaIter B f α x₀` satisfies all
hypotheses of the weighted convergence theorem, yet the unweighted difference quotient
`(α 1)⁻¹ • (x 0 - x 1)` neither belongs to `∂f(x 1)` nor satisfies the dual-norm bound
`1 / ∑ i ∈ Finset.Icc 1 1, α i`. -/
theorem conjecture_unweighted_subgradient_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1]
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let α : ℕ → ℝ := fun _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := ppaIter B f α x₀
    B.PosDef ∧ IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
      Matrix.weightedNorm B (x 0 - 0) ≤ 1 ∧ IsPPASeq B f α x ∧
      (α 1)⁻¹ • (x 0 - x 1) ∉
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f (x 1) ∧
      1 / (∑ i ∈ Finset.Icc 1 1, α i) < Matrix.weightedNorm B⁻¹ ((α 1)⁻¹ • (x 0 - x 1)) := by
  intro B f α x₀ x
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hf : IsClosedProperConvex f := isClosedProperConvex_half_norm_sq
  have hmin : IsMinOn f univ 0 := isMinOn_half_norm_sq_zero
  have hα : ∀ i, 1 ≤ i → 0 < α i := fun _ _ ↦ zero_lt_one
  have hx : IsPPASeq B f α x := isPPASeq_ppaIter hB hf hα x₀
  have hx0_val : x 0 = x₀ := ppaIter_zero B f α x₀
  have hx0_norm : Matrix.weightedNorm B (x 0 - 0) ≤ 1 := by
    rw [hx0_val, sub_zero, Matrix.weightedNorm_def]
    have hinner : ⟪x₀, B.toEuclideanLin x₀⟫_ℝ = 1 := by
      simp only [B, x₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hinner, Real.sqrt_one]
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2 / 5, 0]
  have hx1_eq : x 1 = y₁ := by
    dsimp only [x]; rw [ppaIter_succ, ppaIter_zero]; symm
    rw [eq_scaledWeightedProx_iff_mem_subdifferential hB hf zero_lt_one]
    have hBy : (α 1)⁻¹ • B.toEuclideanLin (x₀ - y₁) = y₁ := by
      ext i
      fin_cases i
      · simp only [α, B, x₀, y₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; norm_num
      · simp [α, B, x₀, y₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hBy]; exact self_mem_subdifferential_half_norm_sq y₁
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-8 / 5, 0]
  have hu_eq : (α 1)⁻¹ • (x 0 - x 1) = u := by
    rw [hx0_val, hx1_eq]; ext i; fin_cases i
    · simp only [α, x₀, y₁, u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; norm_num
    · simp [α, x₀, y₁, u]
  have hnot_sub : (α 1)⁻¹ • (x 0 - x 1) ∉
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f (x 1) := by
    rw [hu_eq, hx1_eq, TauCeti.mem_subdifferential_coe_iff]
    intro hmem
    have htest := hmem u
    rw [innerₗ_apply_apply] at htest
    have hy1_sq : ‖y₁‖ ^ 2 = 4 / 25 := by
      rw [euclidean_norm_sq, Fin.sum_univ_two]
      simp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hu_sq : ‖u‖ ^ 2 = 64 / 25 := by
      rw [euclidean_norm_sq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hinner : ⟪u - y₁, u⟫_ℝ = 48 / 25 := by
      simp only [u, y₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_sub, Pi.star_apply, star_trivial, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    linarith
  have hnorm_gt : 1 / (∑ i ∈ Finset.Icc 1 1, α i) <
      Matrix.weightedNorm B⁻¹ ((α 1)⁻¹ • (x 0 - x 1)) := by
    rw [hu_eq, Finset.Icc_self, Finset.sum_singleton]; dsimp only [α]
    rw [div_one, Matrix.weightedNorm_def]
    have hBinv : B⁻¹ = Matrix.diagonal ![4, 1] := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B])
    have hinner : ⟪u, B⁻¹.toEuclideanLin u⟫_ℝ = 256 / 25 := by
      rw [hBinv]
      simp only [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hinner, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hB, hf, hmin, hx0_norm, hx, hnot_sub, hnorm_gt⟩

/-- **Counterexample to replacing the separator `s` by a different index `k` in the interior
sum-of-squares decomposition of `lagrangianA3`.** On `EuclideanSpace ℝ (Fin 1)` with closed proper
convex objective `f x = (1 / 2) * ‖x‖ ^ 2` minimized at `0`, positive step sizes
`α 1 = 2, α 2 = 2, α 3 = 3` (with interior separator `s = separator α 3 = 2` for `N = 3`), and unit
initial iterate `x₀ = ![1]`, the PPA trajectory `x = ppaIter 1 f α x₀` satisfies all standing
hypotheses, yet evaluating the fourth squared-norm term
`‖stepSum α (k + 2) N • x k - stepSum α (k + 1) N • x (k + 1)‖ ^ 2` at `k = 1` instead of `s = 2`
yields a strict inequality with `lagrangianA3 α 3 x`. -/
theorem lagrangianA3_sos_mid_wrong_index_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let α : ℕ → ℝ := fun i ↦ if i = 3 then 3 else 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := ppaIter 1 f α x₀
    let s : ℕ := separator α 3
    (∀ i, 1 ≤ i → 0 < α i) ∧ IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
      ‖x 0 - 0‖ ≤ 1 ∧ IsPPASeq 1 f α x ∧ s = 2 ∧
      lagrangianA3 α 3 x ≠
        ‖(stepSum α 1 3)⁻¹ • x 0 - (stepSum α 2 3)⁻¹ • x 1‖ ^ 2 +
          ∑ i ∈ Finset.Icc 1 (s - 2),
            ((α (i + 1) * stepSum α 1 3 + 2 * stepSum α 1 i * stepSum α (i + 2) 3) /
              (stepSum α 1 3 * α (i + 1))) *
              ‖(stepSum α (i + 1) 3)⁻¹ • x i - (stepSum α (i + 2) 3)⁻¹ • x (i + 1)‖ ^ 2 +
          ((α s * stepSum α 1 3 + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) 3) /
            (stepSum α 1 3 * α s)) * lagrangianA4 α 3 s x +
          ((stepSum α 1 s - stepSum α (s + 1) 3) * (stepSum α s 3 - stepSum α 1 (s - 1)) /
            (stepSum α 1 3 * α s * α (s + 1) ^ 2 *
              (α s * stepSum α 1 3 + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) 3))) *
            ‖stepSum α (1 + 2) 3 • x 1 - stepSum α (1 + 1) 3 • x (1 + 1)‖ ^ 2 +
          ∑ i ∈ Finset.Icc (s + 1) (3 - 1),
            ((stepSum α 1 i - stepSum α (i + 1) 3) / stepSum α 1 3) *
              ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
                (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2 := by
  intro f α x₀ x s
  obtain ⟨hα, hs2, hs11, hs12, hs13, hs23, hs33⟩ := separator_three_eq_two (α := α) rfl
  have hf : IsClosedProperConvex f := isClosedProperConvex_half_norm_sq
  have hmin : IsMinOn f univ 0 := isMinOn_half_norm_sq_zero
  have hx : IsPPASeq 1 f α x := isPPASeq_ppaIter Matrix.PosDef.one hf hα x₀
  have hx0_le : ‖x 0 - 0‖ ≤ 1 := by
    rw [show x 0 = x₀ from ppaIter_zero 1 f α x₀, sub_zero]; simp [x₀, EuclideanSpace.norm_eq]
  have hstep_quad (c : ℝ) (hc : 0 < c) (p : ℝ) :
      scaledWeightedProx (1 : Matrix (Fin 1) (Fin 1) ℝ) f c (WithLp.toLp 2 ![p]) =
        WithLp.toLp 2 ![p / (1 + c)] := by
    symm
    rw [eq_scaledWeightedProx_iff_mem_subdifferential Matrix.PosDef.one hf hc]
    have hsmul : c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
        (WithLp.toLp 2 ![p] - WithLp.toLp 2 ![p / (1 + c)]) =
        WithLp.toLp 2 ![p / (1 + c)] := by
      ext i; rw [Subsingleton.elim i 0]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero]
      have hc_ne : c ≠ 0 := hc.ne'
      have h1c_ne : 1 + c ≠ 0 := by linarith
      field_simp; ring
    rw [hsmul]; exact self_mem_subdifferential_half_norm_sq _
  have hx1 : x 1 = WithLp.toLp 2 ![1 / 3] := by
    rw [show x 1 = scaledWeightedProx 1 f (α 1) x₀ by
      dsimp only [x]; rw [ppaIter_succ, ppaIter_zero],
      hstep_quad (α 1) (hα 1 le_rfl) 1]; dsimp only [α]; norm_num
  have hx2 : x 2 = WithLp.toLp 2 ![1 / 9] := by
    rw [show x 2 = scaledWeightedProx 1 f (α 2) (x 1) from ppaIter_succ 1 f α x₀ 1, hx1,
      hstep_quad (α 2) (hα 2 (by decide)) (1 / 3)]; dsimp only [α]; norm_num
  have hx3 : x 3 = WithLp.toLp 2 ![1 / 36] := by
    rw [show x 3 = scaledWeightedProx 1 f (α 3) (x 2) from ppaIter_succ 1 f α x₀ 2, hx2,
      hstep_quad (α 3) (hα 3 (by decide)) (1 / 9)]; dsimp only [α]; norm_num
  refine ⟨hα, hf, hmin, hx0_le, hx, hs2, fun hwrong ↦ ?_⟩
  have hαIcc : ∀ k ∈ Finset.Icc 1 3, 0 < α k := fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1
  have hsos := lagrangianA3_eq_sos_sep_mid hαIcc (by omega : 2 ≤ separator α 3)
    (by omega : separator α 3 ≤ 3 - 1) x
  have hdiff : ((stepSum α 1 s - stepSum α (s + 1) 3) * (stepSum α s 3 - stepSum α 1 (s - 1)) /
      (stepSum α 1 3 * α s * α (s + 1) ^ 2 *
        (α s * stepSum α 1 3 + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) 3))) *
      (‖stepSum α (s + 2) 3 • x s - stepSum α (s + 1) 3 • x (s + 1)‖ ^ 2 -
        ‖stepSum α (1 + 2) 3 • x 1 - stepSum α (1 + 1) 3 • x (1 + 1)‖ ^ 2) = 0 := by
    dsimp only [s]; linarith [hsos, hwrong]
  rw [show s = 2 from hs2] at hdiff
  have hnorm_s : ‖stepSum α 4 3 • x 2 - stepSum α 3 3 • x 3‖ ^ 2 = 1 / 144 := by
    rw [stepSum_of_gt (by decide), hs33, hx2, hx3, euclidean_norm_sq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; norm_num
  have hnorm_1 : ‖stepSum α 3 3 • x 1 - stepSum α 2 3 • x 2‖ ^ 2 = 16 / 81 := by
    rw [hs33, hs23, hx1, hx2, euclidean_norm_sq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; norm_num
  change ((stepSum α 1 2 - stepSum α 3 3) * (stepSum α 2 3 - stepSum α 1 1) /
      (stepSum α 1 3 * α 2 * α 3 ^ 2 *
        (α 2 * stepSum α 1 3 + 2 * stepSum α 1 1 * stepSum α 3 3))) *
      (‖stepSum α 4 3 • x 2 - stepSum α 3 3 • x 3‖ ^ 2 -
        ‖stepSum α 3 3 • x 1 - stepSum α 2 3 • x 2‖ ^ 2) = 0 at hdiff
  rw [hnorm_s, hnorm_1, hs11, hs12, hs13, hs23, hs33] at hdiff
  dsimp only [α] at hdiff; norm_num at hdiff

end WitnessesAndCounterexamples

end Papers.arxiv_2301_03175

end

end
