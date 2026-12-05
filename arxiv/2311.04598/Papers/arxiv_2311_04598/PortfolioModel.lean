module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pulak Swain and Akshay Kumar Ojha, "Robust Portfolio Optimization under Ambiguous Chance
Constraints", arXiv:2311.04598 (arXiv:2311.04598v1), https://arxiv.org/abs/2311.04598.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Markowitz Portfolio Model and Ambiguous Chance Constraints (`arXiv:2311.04598v1`, Sec. 1–2)

Formalization of Sections 1 and 2 of Pulak Swain and Akshay Kumar Ojha, *Robust Portfolio
Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`,
`template.tex`):

1. **Sample Asset Means, Covariances, and Portfolio Moments (Section 1)**:
   Empirical mean returns $\mu_i = \frac{1}{T} \sum_{t=1}^T r_{it}$ (`sampleMean`),
   sample covariance $\Sigma_{ij} = \frac{1}{T} \sum_{t=1}^T (r_{it} - \mu_i)(r_{jt} - \mu_j)$
   (`sampleCovMatrix`), portfolio return and variance identities, positive semidefiniteness of
   `sampleCovMatrix`, and the nominal Markowitz QP (`eq*`, `eq2a`) on `portfolioSimplex n` via
   `Optimization.qpObj` and `Optimization.IsQPPrimalOpt`.
2. **Uncertain Optimization and Robust Counterpart (Section 2.1, Definitions 1–4)**:
   Affine data perturbation $\bm{u}(\bm{\zeta}) = \bm{u}^{(0)} + \sum_{j=1}^n \zeta_j \bm{u}^{(j)}$
   (`affineShift`), robust feasibility (`\label{def1}`, `IsRobustFeasible`), robust objective
   value (`\label{def2}`, `robustValue`, `robustMaxValue`), robust counterpart optimality
   (`\label{def3}`–`\label{def4}`, `IsRobustOptimal`), and the uncertain portfolio constraint
   `(\ref{eq3a})`.
3. **Ambiguous Chance Constraints and Portfolio JCC (`Section 2.2–2.3`)**:
   Single-distribution and ambiguous chance constraints `(\ref{eq1})`–`(\ref{eq2})`
   (`IsAmbiguousChanceFeasible`), and the ambiguous chance-constrained portfolio optimization
   model `(\ref{eq4})`–`(\ref{eq5})` (`IsAmbiguousPortfolioFeasible`,
   `IsAmbiguousPortfolioOptimal`), expressed directly via `ChanceConstrained.IsDRJCCFeasible`.

## Main declarations

- `Papers.«arxiv-2311.04598».sampleMean`, `Papers.«arxiv-2311.04598».sampleCov`,
  `Papers.«arxiv-2311.04598».sampleCovMatrix`,
  `Papers.«arxiv-2311.04598».sampleCovMatrix_posSemidef`,
  `Papers.«arxiv-2311.04598».portfolioSimplex`, `Papers.«arxiv-2311.04598».portfolioRisk`,
  `Papers.«arxiv-2311.04598».IsNominalMarkowitzFeasible`,
  `Papers.«arxiv-2311.04598».isNominalMarkowitzFeasible_one_iff`,
  `Papers.«arxiv-2311.04598».IsNominalMarkowitzOptimal`,
  `Papers.«arxiv-2311.04598».isNominalMarkowitzOptimal_iff_isQPPrimalOpt`,
  `Papers.«arxiv-2311.04598».existsUnique_isNominalMarkowitzOptimal_of_posDef`.
- `Papers.«arxiv-2311.04598».affineShift`, `Papers.«arxiv-2311.04598».IsRobustFeasible`,
  `Papers.«arxiv-2311.04598».robustValue`, `Papers.«arxiv-2311.04598».robustMaxValue`,
  `Papers.«arxiv-2311.04598».IsRobustOptimal`.
- `Papers.«arxiv-2311.04598».IsAmbiguousChanceFeasible`,
  `Papers.«arxiv-2311.04598».portfolioReturnPerturbed`,
  `Papers.«arxiv-2311.04598».portfolioLoss`,
  `Papers.«arxiv-2311.04598».IsUncertainPortfolioFeasible`,
  `Papers.«arxiv-2311.04598».IsAmbiguousPortfolioFeasible`,
  `Papers.«arxiv-2311.04598».isAmbiguousPortfolioFeasible_iff_isAmbiguousChanceFeasible`,
  `Papers.«arxiv-2311.04598».isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible`,
  `Papers.«arxiv-2311.04598».IsAmbiguousPortfolioOptimal`.

## Source correspondence

Anchored to `template.tex` (compiled text strictly before
`\end{document}`):
- Section 1 (`\label{section 1}`, `eq*`): `sampleMean`, `sampleCov`, `sampleCovMatrix`,
  `sampleCovMatrix_posSemidef`, `portfolioRisk`, `IsNominalMarkowitzFeasible`,
  `isNominalMarkowitzFeasible_one_iff`, `IsNominalMarkowitzOptimal`,
  `isNominalMarkowitzOptimal_iff_isQPPrimalOpt`,
  `existsUnique_isNominalMarkowitzOptimal_of_posDef`.
- Section 2.1 (`\label{eq0}`, `\label{def1}`, `\label{def2}`, `\label{def3}`, `\label{def4}`):
  `affineShift`, `IsRobustFeasible`, `robustValue`, `robustMaxValue`, `IsRobustOptimal`.
- Section 2.2–2.3 (`\label{eq1}`, `\label{eq2}`, `\label{eq2a}`, `\label{eq3a}`, `\label{eq4}`,
  `\label{eq5}`): `IsAmbiguousChanceFeasible`, `portfolioReturnPerturbed`, `portfolioLoss`,
  `IsUncertainPortfolioFeasible`, `IsAmbiguousPortfolioFeasible`,
  `isAmbiguousPortfolioFeasible_iff_isAmbiguousChanceFeasible`,
  `isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible`, `IsAmbiguousPortfolioOptimal`.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2311_04598

/-! ### 1. Empirical sample moments, portfolio simplex, and nominal Markowitz QP -/

section SampleMoments

variable {n T : ℕ}

/-- Empirical mean return $\mu_i = \frac{1}{T} \sum_{t=0}^{T-1} r_{it}$ of asset `i`
(`0` when `T = 0`). -/
noncomputable def sampleMean (r : Fin n → Fin T → ℝ) (i : Fin n) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, r i t

/-- Definitional formula for `sampleMean`. -/
theorem sampleMean_def (r : Fin n → Fin T → ℝ) (i : Fin n) :
    sampleMean r i = (T : ℝ)⁻¹ * ∑ t : Fin T, r i t := rfl

/-- Empirical covariance
$\sigma_{ij} = \frac{1}{T} \sum_{t=0}^{T-1} (r_{it} - \mu_i)(r_{jt} - \mu_j)$. -/
noncomputable def sampleCov (r : Fin n → Fin T → ℝ) (i j : Fin n) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (r i t - sampleMean r i) * (r j t - sampleMean r j)

/-- Definitional formula for `sampleCov`. -/
theorem sampleCov_def (r : Fin n → Fin T → ℝ) (i j : Fin n) :
    sampleCov r i j =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (r i t - sampleMean r i) * (r j t - sampleMean r j) := rfl

/-- Empirical asset covariance matrix $\Sigma = (\sigma_{ij})_{i,j}$. -/
noncomputable def sampleCovMatrix (r : Fin n → Fin T → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (sampleCov r)

/-- Definitional entry formula for `sampleCovMatrix`. -/
@[simp, grind =]
theorem sampleCovMatrix_apply (r : Fin n → Fin T → ℝ) (i j : Fin n) :
    sampleCovMatrix r i j = sampleCov r i j := rfl

/-- Empirical covariance matrix is symmetric. -/
theorem sampleCovMatrix_isSymm (r : Fin n → Fin T → ℝ) : (sampleCovMatrix r).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sampleCovMatrix_apply, sampleCov_def, mul_comm]

/-- Portfolio variance computed from empirical returns equals the non-negative average squared
centered portfolio return. -/
theorem dotProduct_sampleCovMatrix_mulVec (r : Fin n → Fin T → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (sampleCovMatrix r *ᵥ x) =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (∑ i : Fin n, x i * (r i t - sampleMean r i)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, sampleCovMatrix_apply, sampleCov_def]
  have hinner : ∀ i j : Fin n,
      x i * (((T : ℝ)⁻¹ * ∑ t : Fin T,
          (r i t - sampleMean r i) * (r j t - sampleMean r j)) * x j) =
        ∑ t : Fin T, (T : ℝ)⁻¹ *
          ((x i * (r i t - sampleMean r i)) * (x j * (r j t - sampleMean r j))) := fun i j ↦ by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  calc
    (∑ i : Fin n, x i * ∑ j : Fin n,
        ((T : ℝ)⁻¹ * ∑ t : Fin T, (r i t - sampleMean r i) * (r j t - sampleMean r j)) * x j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (T : ℝ)⁻¹ *
            ((x i * (r i t - sampleMean r i)) * (x j * (r j t - sampleMean r j))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hinner i j
    _ = ∑ i : Fin n, ∑ t : Fin T, ∑ j : Fin n, (T : ℝ)⁻¹ *
          ((x i * (r i t - sampleMean r i)) * (x j * (r j t - sampleMean r j))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ t : Fin T, ∑ i : Fin n, ∑ j : Fin n, (T : ℝ)⁻¹ *
          ((x i * (r i t - sampleMean r i)) * (x j * (r j t - sampleMean r j))) :=
        Finset.sum_comm
    _ = (T : ℝ)⁻¹ * ∑ t : Fin T, (∑ i : Fin n, x i * (r i t - sampleMean r i)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]

/-- Every empirical covariance matrix `sampleCovMatrix r` is positive semidefinite. -/
theorem sampleCovMatrix_posSemidef (r : Fin n → Fin T → ℝ) :
    (sampleCovMatrix r).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (sampleCovMatrix_isSymm r) fun x ↦ ?_
  simp only [star_trivial, dotProduct_sampleCovMatrix_mulVec]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)

end SampleMoments

section NominalMarkowitz

variable {n : ℕ}

/-- Standard Markowitz portfolio simplex $\{x \in \mathbb{R}^n \mid x \ge 0,\; \sum_i x_i = 1\}$. -/
def portfolioSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1}

/-- Definitional unfolding of `portfolioSimplex`. -/
theorem portfolioSimplex_def (n : ℕ) :
    portfolioSimplex n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1} := rfl

@[simp, grind =]
theorem mem_portfolioSimplex_iff {x : Fin n → ℝ} :
    x ∈ portfolioSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 :=
  Iff.rfl

/-- Convexity of the Markowitz portfolio simplex `portfolioSimplex n`. -/
theorem convex_portfolioSimplex (n : ℕ) : Convex ℝ (portfolioSimplex n) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx1, hy1, mul_one, mul_one, hab]

/-- Portfolio risk objective $\frac{1}{2} x^\top \Sigma x$, matching
`Optimization.qpObj SigmaMat 0 x`. -/
noncomputable def portfolioRisk (SigmaMat : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Optimization.qpObj SigmaMat 0 x

/-- Definitional equality linking `portfolioRisk` to `Optimization.qpObj SigmaMat 0`. -/
theorem portfolioRisk_def (SigmaMat : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    portfolioRisk SigmaMat x = (1 / 2 : ℝ) * (x ⬝ᵥ (SigmaMat *ᵥ x)) := by
  simp [portfolioRisk, Optimization.qpObj_zero_grad]

/-- Nominal Markowitz portfolio feasibility (`\ref{eq2a}`): `x ∈ portfolioSimplex n` and
`τ ≤ μ ⬝ᵥ x`. -/
def IsNominalMarkowitzFeasible (μ : Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ portfolioSimplex n ∧ τ ≤ μ ⬝ᵥ x

/-- Definitional unfolding of `IsNominalMarkowitzFeasible`. -/
theorem isNominalMarkowitzFeasible_def (μ : Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    IsNominalMarkowitzFeasible μ τ x ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i : Fin n, x i = 1) ∧ τ ≤ μ ⬝ᵥ x := by
  simp only [IsNominalMarkowitzFeasible, mem_portfolioSimplex_iff, and_assoc]

@[simp, grind =]
theorem isNominalMarkowitzFeasible_iff {μ : Fin n → ℝ} {τ : ℝ} {x : Fin n → ℝ} :
    IsNominalMarkowitzFeasible μ τ x ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i : Fin n, x i = 1) ∧ τ ≤ μ ⬝ᵥ x :=
  isNominalMarkowitzFeasible_def μ τ x

/-- Unit-target specialization (`\ref{eq*}`, `τ = 1`) of `IsNominalMarkowitzFeasible`. -/
theorem isNominalMarkowitzFeasible_one_iff (μ : Fin n → ℝ) (x : Fin n → ℝ) :
    IsNominalMarkowitzFeasible μ 1 x ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i : Fin n, x i = 1) ∧ 1 ≤ μ ⬝ᵥ x :=
  isNominalMarkowitzFeasible_iff

/-- Constraint index type for expressing the nominal Markowitz feasible region as a linear
inequality polyhedron $A x \le b$ (`Sum.inl i` for $-x_i \le 0$, `Sum.inr true` for $\sum x \le 1$,
`Sum.inr false` for $-\sum x \le -1$, `none` for $-\mu^\top x \le -\tau$). -/
abbrev NominalMarkowitzIdx (n : ℕ) := Option (Fin n ⊕ Bool)

/-- Constraint matrix for the nominal Markowitz QP `(\ref{eq2a})`. -/
def nominalMarkowitzMatrix (μ : Fin n → ℝ) :
    Matrix (NominalMarkowitzIdx n) (Fin n) ℝ :=
  Matrix.of fun idx j ↦ match idx with
    | none => -μ j
    | some (Sum.inl i) => if i = j then -1 else 0
    | some (Sum.inr true) => 1
    | some (Sum.inr false) => -1

/-- Constraint right-hand side for the nominal Markowitz QP `(\ref{eq2a})`. -/
def nominalMarkowitzRhs (τ : ℝ) : NominalMarkowitzIdx n → ℝ
  | none => -τ
  | some (Sum.inl _) => 0
  | some (Sum.inr true) => 1
  | some (Sum.inr false) => -1

/-- Equivalence between `IsNominalMarkowitzFeasible` and `Optimization.IsQPFeasible` for
`nominalMarkowitzMatrix μ`, `nominalMarkowitzRhs τ`. -/
theorem isNominalMarkowitzFeasible_iff_isQPFeasible (μ : Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    IsNominalMarkowitzFeasible μ τ x ↔
      Optimization.IsQPFeasible (nominalMarkowitzMatrix μ) (nominalMarkowitzRhs τ) x := by
  rw [isNominalMarkowitzFeasible_iff, Optimization.isQPFeasible_iff]
  constructor
  · rintro ⟨hx0, hxsum, hxmu⟩ idx
    rcases idx with _ | (i | b)
    · simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply]
      change ∑ j : Fin n, (-μ j) * x j ≤ -τ
      simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact hxmu
    · simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply]
      change ∑ j : Fin n, (if i = j then (-1 : ℝ) else 0) * x j ≤ 0
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      linarith [hx0 i]
    · cases b
      · simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply]
        change ∑ j : Fin n, (-1 : ℝ) * x j ≤ -1
        simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
        linarith
      · simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply]
        change ∑ j : Fin n, (1 : ℝ) * x j ≤ 1
        simp only [one_mul]
        linarith
  · intro hqp
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have hi := hqp (some (Sum.inl i))
      simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply] at hi
      change ∑ j : Fin n, (if i = j then (-1 : ℝ) else 0) * x j ≤ 0 at hi
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hi
      linarith
    · have hle := hqp (some (Sum.inr true))
      have hge := hqp (some (Sum.inr false))
      simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply]
        at hle hge
      change ∑ j : Fin n, (1 : ℝ) * x j ≤ 1 at hle
      change ∑ j : Fin n, (-1 : ℝ) * x j ≤ -1 at hge
      simp only [one_mul, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hle hge
      exact le_antisymm hle hge
    · have hret := hqp none
      simp only [nominalMarkowitzMatrix, nominalMarkowitzRhs, Matrix.mulVec, Matrix.of_apply]
        at hret
      change ∑ j : Fin n, (-μ j) * x j ≤ -τ at hret
      simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hret
      exact hret

/-- Global optimality for the nominal Markowitz quadratic program `(\ref{eq2a})`. -/
def IsNominalMarkowitzOptimal (SigmaMat : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (τ : ℝ)
    (x : Fin n → ℝ) : Prop :=
  IsNominalMarkowitzFeasible μ τ x ∧
    ∀ y : Fin n → ℝ, IsNominalMarkowitzFeasible μ τ y →
      portfolioRisk SigmaMat x ≤ portfolioRisk SigmaMat y

/-- Characterization of nominal Markowitz optimality as `Optimization.IsQPPrimalOpt`. -/
theorem isNominalMarkowitzOptimal_iff_isQPPrimalOpt (SigmaMat : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) (τ : ℝ) (x : Fin n → ℝ) :
    IsNominalMarkowitzOptimal SigmaMat μ τ x ↔
      Optimization.IsQPPrimalOpt SigmaMat 0 (nominalMarkowitzMatrix μ)
        (nominalMarkowitzRhs τ) x := by
  simp only [IsNominalMarkowitzOptimal, Optimization.isQPPrimalOpt_iff,
    isNominalMarkowitzFeasible_iff_isQPFeasible, portfolioRisk]

/-- Existence and uniqueness of the optimal nominal Markowitz portfolio when `SigmaMat.PosDef`
and the feasible set is nonempty. -/
theorem existsUnique_isNominalMarkowitzOptimal_of_posDef {SigmaMat : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaMat.PosDef) (μ : Fin n → ℝ) (τ : ℝ)
    (hfeas : ∃ x₀ : Fin n → ℝ, IsNominalMarkowitzFeasible μ τ x₀) :
    ∃! x : Fin n → ℝ, IsNominalMarkowitzOptimal SigmaMat μ τ x := by
  have hfeas' : ∃ x₀ : Fin n → ℝ,
      Optimization.IsQPFeasible (nominalMarkowitzMatrix μ) (nominalMarkowitzRhs τ) x₀ := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    exact ⟨x₀, (isNominalMarkowitzFeasible_iff_isQPFeasible μ τ x₀).mp hx₀⟩
  obtain ⟨xStar, hxStar, hxUniq⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef hSigma 0
      (nominalMarkowitzMatrix μ) (nominalMarkowitzRhs τ) hfeas'
  exact ⟨xStar, (isNominalMarkowitzOptimal_iff_isQPPrimalOpt SigmaMat μ τ xStar).mpr hxStar,
    fun y hy ↦ hxUniq y ((isNominalMarkowitzOptimal_iff_isQPPrimalOpt SigmaMat μ τ y).mp hy)⟩

end NominalMarkowitz

/-! ### 2. Uncertain Optimization, Robust Counterpart, and Ambiguous Chance Constraints -/

section RobustAndAmbiguous

variable {X U ι : Type*}

/-- Affine perturbation map $\bm{u}(\bm{\zeta}) = \bm{u}^{(0)} + \sum_{j} \zeta_j \bm{u}^{(j)}$
(`eq0`, `eq1`, `eq3a`). -/
def affineShift [Fintype ι] [AddCommMonoid U] [Module ℝ U]
    (u0 : U) (shifts : ι → U) (ζ : ι → ℝ) : U :=
  u0 + ∑ j : ι, ζ j • shifts j

/-- Definitional formula for `affineShift`. -/
theorem affineShift_def [Fintype ι] [AddCommMonoid U] [Module ℝ U]
    (u0 : U) (shifts : ι → U) (ζ : ι → ℝ) :
    affineShift u0 shifts ζ = u0 + ∑ j : ι, ζ j • shifts j := rfl

@[simp, grind =]
theorem affineShift_zero [Fintype ι] [AddCommMonoid U] [Module ℝ U]
    (u0 : U) (shifts : ι → U) : affineShift u0 shifts 0 = u0 := by
  simp [affineShift_def]

/-- Robust feasibility (`\label{def1}`): `c x u ≥ 0` for all `u ∈ Uset` (matching `eq0`; note
Definition 1/3 in the source text write `≤ 0` while `eq0`/`eq1` write `≥ 0`). -/
def IsRobustFeasible (c : X → U → ℝ) (Uset : Set U) (x : X) : Prop :=
  ∀ u ∈ Uset, 0 ≤ c x u

/-- Robust objective value $\widehat{f}(x) = \sup_{u \in \mathscr{U}} f(x, u)$ for minimization
(`\label{def2}`). -/
noncomputable def robustValue (f : X → U → ℝ) (Uset : Set U) (x : X) : ℝ :=
  sSup ((fun u ↦ f x u) '' Uset)

/-- Robust objective value $\widehat{f}(x) = \inf_{u \in \mathscr{U}} f(x, u)$ for maximization
problems (Section 2.1, remark following `\label{def2}`). -/
noncomputable def robustMaxValue (f : X → U → ℝ) (Uset : Set U) (x : X) : ℝ :=
  sInf ((fun u ↦ f x u) '' Uset)

/-- Robust counterpart optimal solution (`\label{def3}`, `\label{def4}`): `x` is robust feasible
and minimizes `robustValue f Uset` among all robust feasible solutions. -/
def IsRobustOptimal (f c : X → U → ℝ) (Uset : Set U) (x : X) : Prop :=
  IsRobustFeasible c Uset x ∧ ∀ y : X, IsRobustFeasible c Uset y →
    robustValue f Uset x ≤ robustValue f Uset y

/-- General ambiguous chance constraint (`\ref{eq1}`, `\ref{eq2}`): for every `P ∈ Pset`,
`P.real {ζ | 0 ≤ c x (affineShift u0 shifts ζ)} ≥ β`. -/
def IsAmbiguousChanceFeasible [Fintype ι] [AddCommMonoid U] [Module ℝ U]
    (Pset : Set (Measure (ι → ℝ))) (c : X → U → ℝ) (u0 : U) (shifts : ι → U)
    (β : ℝ) (x : X) : Prop :=
  ∀ P ∈ Pset, β ≤ P.real {ζ : ι → ℝ | 0 ≤ c x (affineShift u0 shifts ζ)}

/-- Definitional unfolding of `IsAmbiguousChanceFeasible`. -/
theorem isAmbiguousChanceFeasible_def [Fintype ι] [AddCommMonoid U] [Module ℝ U]
    (Pset : Set (Measure (ι → ℝ))) (c : X → U → ℝ) (u0 : U) (shifts : ι → U)
    (β : ℝ) (x : X) :
    IsAmbiguousChanceFeasible Pset c u0 shifts β x ↔
      ∀ P ∈ Pset, β ≤ P.real {ζ : ι → ℝ | 0 ≤ c x (affineShift u0 shifts ζ)} :=
  Iff.rfl

variable {n : ℕ}

/-- Affine-perturbed expected return
$\bm{\mu}(\bm{\zeta}) = \bm{\mu}^{(0)} + \sum_{j=1}^n \zeta_j \bm{\mu}^{(j)}$
evaluated as a portfolio return $[\bm{\mu}(\bm{\zeta})]^\top \bm{x}$ (`eq3a`, `eq4`). -/
def portfolioReturnPerturbed (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (x ζ : Fin n → ℝ) : ℝ :=
  (affineShift μ0 shifts ζ) ⬝ᵥ x

/-- Explicit componentwise expansion matching `eq10e` / `eq11` in Section 4:
$[\bm{\mu}(\bm{\zeta})]^\top \bm{x}
  = \sum_j \mu^{(0)}_j x_j + \sum_j (\sum_i \mu^{(j)}_i x_i) \zeta_j$. -/
theorem portfolioReturnPerturbed_eq (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (x ζ : Fin n → ℝ) :
    portfolioReturnPerturbed μ0 shifts x ζ =
      μ0 ⬝ᵥ x + ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j := by
  have heq : affineShift μ0 shifts ζ = μ0 + ∑ j : Fin n, ζ j • shifts j := rfl
  rw [portfolioReturnPerturbed, heq, add_dotProduct]
  congr 1
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Portfolio return shortfall $\tau - [\bm{\mu}(\bm{\zeta})]^\top \bm{x}$ (`eq5`, `eq6a`). -/
def portfolioLoss (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ)
    (x ζ : Fin n → ℝ) : ℝ :=
  τ - portfolioReturnPerturbed μ0 shifts x ζ

/-- Definitional formula for `portfolioLoss`. -/
theorem portfolioLoss_def (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ)
    (x ζ : Fin n → ℝ) :
    portfolioLoss μ0 shifts τ x ζ = τ - portfolioReturnPerturbed μ0 shifts x ζ := rfl

/-- Positivity characterization of `portfolioLoss`. -/
@[simp, grind =]
theorem portfolioLoss_pos_iff (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ)
    (x ζ : Fin n → ℝ) :
    0 < portfolioLoss μ0 shifts τ x ζ ↔ portfolioReturnPerturbed μ0 shifts x ζ < τ :=
  sub_pos

/-- Componentwise expansion of `portfolioLoss`. -/
theorem portfolioLoss_eq (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ : ℝ)
    (x ζ : Fin n → ℝ) :
    portfolioLoss μ0 shifts τ x ζ =
      (τ - μ0 ⬝ᵥ x) - ∑ j : Fin n, ((shifts j) ⬝ᵥ x) * ζ j := by
  rw [portfolioLoss_def, portfolioReturnPerturbed_eq]
  ring

/-- Deterministic uncertain portfolio feasibility (`\ref{eq3a}`): `x ∈ portfolioSimplex n` and
`τ ≤ μ ⬝ᵥ x` for all `μ ∈ Umu`. -/
def IsUncertainPortfolioFeasible (Umu : Set (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ portfolioSimplex n ∧ ∀ μ ∈ Umu, τ ≤ μ ⬝ᵥ x

/-- Definitional unfolding of `IsUncertainPortfolioFeasible`. -/
theorem isUncertainPortfolioFeasible_def (Umu : Set (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) :
    IsUncertainPortfolioFeasible Umu τ x ↔ x ∈ portfolioSimplex n ∧ ∀ μ ∈ Umu, τ ≤ μ ⬝ᵥ x :=
  Iff.rfl

@[simp, grind =]
theorem isUncertainPortfolioFeasible_iff {Umu : Set (Fin n → ℝ)} {τ : ℝ} {x : Fin n → ℝ} :
    IsUncertainPortfolioFeasible Umu τ x ↔ x ∈ portfolioSimplex n ∧ ∀ μ ∈ Umu, τ ≤ μ ⬝ᵥ x :=
  Iff.rfl

/-- Ambiguous chance-constrained portfolio feasibility (`eq4`, `eq5`): for every `P ∈ Pset`,
`P.real {ζ | τ ≤ portfolioReturnPerturbed μ0 shifts x ζ} ≥ β` and `x ∈ portfolioSimplex n`. -/
def IsAmbiguousPortfolioFeasible (Pset : Set (Measure (Fin n → ℝ)))
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ portfolioSimplex n ∧
    ∀ P ∈ Pset, β ≤ P.real {ζ | τ ≤ portfolioReturnPerturbed μ0 shifts x ζ}

/-- Definitional unfolding of `IsAmbiguousPortfolioFeasible`. -/
theorem isAmbiguousPortfolioFeasible_def (Pset : Set (Measure (Fin n → ℝ)))
    (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ) (τ β : ℝ) (x : Fin n → ℝ) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ↔
      x ∈ portfolioSimplex n ∧
        ∀ P ∈ Pset, β ≤ P.real {ζ | τ ≤ portfolioReturnPerturbed μ0 shifts x ζ} :=
  Iff.rfl

@[simp, grind =]
theorem isAmbiguousPortfolioFeasible_iff {Pset : Set (Measure (Fin n → ℝ))}
    {μ0 : Fin n → ℝ} {shifts : Fin n → Fin n → ℝ} {τ β : ℝ} {x : Fin n → ℝ} :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ↔
      x ∈ portfolioSimplex n ∧
        ∀ P ∈ Pset, β ≤ P.real {ζ | τ ≤ portfolioReturnPerturbed μ0 shifts x ζ} :=
  Iff.rfl

/-- Specialization of `IsAmbiguousChanceFeasible` (`\ref{eq2}`) with return-surplus constraint
`c x μ = μ ⬝ᵥ x - τ` to `IsAmbiguousPortfolioFeasible` (`\ref{eq4}`). -/
theorem isAmbiguousPortfolioFeasible_iff_isAmbiguousChanceFeasible
    (Pset : Set (Measure (Fin n → ℝ))) (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ β : ℝ) (x : Fin n → ℝ) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ↔
      x ∈ portfolioSimplex n ∧
        IsAmbiguousChanceFeasible Pset (fun y μ ↦ μ ⬝ᵥ y - τ) μ0 shifts β x := by
  simp only [IsAmbiguousPortfolioFeasible, IsAmbiguousChanceFeasible, portfolioReturnPerturbed,
    sub_nonneg]

/-- Definitional bridge showing `IsAmbiguousPortfolioFeasible` coincides with
`x ∈ portfolioSimplex n` and
`ChanceConstrained.IsDRJCCFeasible Pset (fun _ ↦ portfolioLoss μ0 shifts τ) (1 - β) x`. -/
theorem isAmbiguousPortfolioFeasible_iff_isDRJCCFeasible
    (Pset : Set (Measure (Fin n → ℝ))) (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ β : ℝ) (x : Fin n → ℝ) :
    IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ↔
      x ∈ portfolioSimplex n ∧
        ChanceConstrained.IsDRJCCFeasible Pset
          (fun (_ : Fin 1) ↦ portfolioLoss μ0 shifts τ) (1 - β) x := by
  simp only [IsAmbiguousPortfolioFeasible, ChanceConstrained.isDRJCCFeasible_iff,
    ChanceConstrained.isMeasureJCCFeasible_fin_one_iff, portfolioLoss, sub_nonpos,
    sub_sub_cancel]

/-- Global optimal solution of the ambiguous chance-constrained portfolio model `(\ref{eq4})`. -/
def IsAmbiguousPortfolioOptimal (SigmaMat : Matrix (Fin n) (Fin n) ℝ)
    (Pset : Set (Measure (Fin n → ℝ))) (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ β : ℝ) (x : Fin n → ℝ) : Prop :=
  IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ∧
    ∀ y : Fin n → ℝ, IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β y →
      portfolioRisk SigmaMat x ≤ portfolioRisk SigmaMat y

/-- Definitional unfolding of `IsAmbiguousPortfolioOptimal`. -/
theorem isAmbiguousPortfolioOptimal_def (SigmaMat : Matrix (Fin n) (Fin n) ℝ)
    (Pset : Set (Measure (Fin n → ℝ))) (μ0 : Fin n → ℝ) (shifts : Fin n → Fin n → ℝ)
    (τ β : ℝ) (x : Fin n → ℝ) :
    IsAmbiguousPortfolioOptimal SigmaMat Pset μ0 shifts τ β x ↔
      IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ∧
        ∀ y : Fin n → ℝ, IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β y →
          portfolioRisk SigmaMat x ≤ portfolioRisk SigmaMat y :=
  Iff.rfl

@[simp, grind =]
theorem isAmbiguousPortfolioOptimal_iff {SigmaMat : Matrix (Fin n) (Fin n) ℝ}
    {Pset : Set (Measure (Fin n → ℝ))} {μ0 : Fin n → ℝ} {shifts : Fin n → Fin n → ℝ}
    {τ β : ℝ} {x : Fin n → ℝ} :
    IsAmbiguousPortfolioOptimal SigmaMat Pset μ0 shifts τ β x ↔
      IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β x ∧
        ∀ y : Fin n → ℝ, IsAmbiguousPortfolioFeasible Pset μ0 shifts τ β y →
          portfolioRisk SigmaMat x ≤ portfolioRisk SigmaMat y :=
  Iff.rfl

end RobustAndAmbiguous

end Papers.arxiv_2311_04598
