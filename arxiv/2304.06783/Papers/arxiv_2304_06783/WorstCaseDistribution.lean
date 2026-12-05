module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Shuhao Yan, Eilyan Bitar, "A
   Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance",
   arXiv:2304.06783v2, https://arxiv.org/abs/2304.06783v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06783.QuadraticDuality

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2304_06783.Example
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Worst-Case Distribution Characterization for Quadratic Wasserstein DRO

Formalization of Section IV-B (`Reformulation.tex`) of Al Taha, Yan, and Bitar, *A Distributionally
Robust Approach to Regret Optimal Control using the Wasserstein Distance* (`arXiv:2304.06783`),
inside `namespace Papers.«arxiv-2304.06783»`, under standard Lean axioms:

1. **Worst-Case Linear Map, Pushforward Distribution, and Multiplier Equation**: definitions of
   `worstCaseLinearMatrix` `A_γ := γ (γ I - C)⁻¹` (`eq:w_star`), pushforward measure
   `worstCasePushforward P₀ C γ := P₀.map A_γ.toEuclideanLin`, and algebraic optimality condition
   `worstCaseMultiplierEq r M₀ C γ` (`Tr(((γ (γ I - C)⁻¹ - I)² M₀)) = r²`, `eq:opt_cond`), together
   with symmetry and commutativity identities for `A_γ - I`.
2. **Feasibility, Moments, and Expectation Identities for `P^\star`**: probability measure property,
   finite second moment, second-moment matrix `A_γ M₀ A_γ`, expected quadratic form
   `γ² Tr((γ I - C)⁻¹ M₀ (γ I - C)⁻¹ C)`, type-2 Wasserstein distance bound `W_2(P^\star, P₀) ≤ r`,
   and membership in `Optimization.wassersteinMomentBall 2 P₀ r`.
3. **Dual Objective Derivatives, Strict Convexity, and Existence & Uniqueness of `γ^\star`**:
   spectral decomposition of `g(γ) = γ r² + Tr(M₀ C) + Tr(M₀ C² (γ I - C)⁻¹)` on
   `(λ_max(C), ∞)`, first derivative `r² - Tr((γ (γ I - C)⁻¹ - I)² M₀)`, second derivative
   `2 Tr(M₀ C² (γ I - C)⁻³) > 0`, strict convexity (`StrictConvexOn`), uniqueness of solutions to
   `worstCaseMultiplierEq`, and existence & uniqueness when `r > 0`, `M₀ ≻ 0`, and `λ_max(C) > 0`.
4. **Main Theorem 3 (`thm:worst_dist`, `worst_dist`)**: attainment of the primal-dual value
   `𝔼_{P^\star}[wᵀ C w] = g(γ^\star)` and global optimality `IsGreatest` over the type-2 Wasserstein
   ball.
5. **Extremality on the Wasserstein Ball Boundary**: Gelbrich-type coupling lower bound
   `r² ≤ 𝔼_π[‖w^\star - w‖²]` via block second-moment positive semidefiniteness along the
   eigenbasis of `C`, proving `W_2(P^\star, P₀) = r`.

## Main declarations

- `worstCaseLinearMatrix`, `worstCasePushforward`, `worstCaseMultiplierEq`,
  `isSymm_smul_one_sub_inv`, `isSymm_worstCaseLinearMatrix`,
  `worstCaseLinearMatrix_sub_one_eq_inv_mul`, `worstCaseLinearMatrix_sub_one_sq_eq`.
- `isProbabilityMeasure_worstCasePushforward`, `hasFiniteMoment_worstCasePushforward`,
  `secondMomentMatrix_worstCasePushforward`, `integral_quadForm_worstCasePushforward`,
  `wassersteinEDist_worstCasePushforward_le`, `mem_wassersteinMomentBall_worstCasePushforward`.
- `quadDualObjective_eq_add_trace_sq_inv`, `hasDerivAt_quadDualObjective`,
  `hasDerivAt_deriv_quadDualObjective`, `pos_trace_mul_sq_inv_cube`,
  `strictConvexOn_quadDualObjective`, `unique_worstCaseMultiplierEq`,
  `existsUnique_worstCaseMultiplierEq_of_maxEigenvalue_pos`.
- `integral_quadForm_worstCasePushforward_eq_quadDualObjective`, `worst_dist`,
  `sSup_quadForm_eq_integral_worstCasePushforward`.
- `integral_norm_sub_sq_ge_of_isCoupling_worstCasePushforward`,
  `wassersteinEDist_worstCasePushforward_eq`, `worst_dist_intended_domain_witness`.

## Source correspondence

`Reformulation.tex` (`\label{sec:reformulation}`, Section IV-B):
`\label{thm:worst_dist}`, `\label{eq:opt_cond}`, `\label{eq:w_star}`, and the Gelbrich boundary
remark (`\cite[Theorem 2.1]{gelbrich1990formula}`).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2304_06783

/-! ### Section 1: Worst-Case Linear Map, Pushforward Distribution, and Multiplier Equation -/

section WorstCaseDefs

variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]

/-- Worst-case linear transformation matrix `A_γ := γ (γ I - C)⁻¹` (`eq:w_star`). -/
@[expose] def worstCaseLinearMatrix (C : Matrix ι_x ι_x ℝ) (γ : ℝ) : Matrix ι_x ι_x ℝ :=
  γ • (γ • 1 - C)⁻¹

theorem worstCaseLinearMatrix_def (C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    worstCaseLinearMatrix C γ = γ • (γ • 1 - C)⁻¹ := rfl

@[simp, grind =]
theorem worstCaseLinearMatrix_apply (C : Matrix ι_x ι_x ℝ) (γ : ℝ) (i j : ι_x) :
    worstCaseLinearMatrix C γ i j = (γ • (γ • 1 - C)⁻¹) i j := rfl

/-- Pushforward distribution `P^\star := (z ↦ γ (γ I - C)⁻¹ z)_# P₀` (`eq:w_star`). -/
@[expose] def worstCasePushforward (P₀ : Measure (EuclideanSpace ℝ ι_x)) (C : Matrix ι_x ι_x ℝ)
    (γ : ℝ) : Measure (EuclideanSpace ℝ ι_x) :=
  P₀.map (worstCaseLinearMatrix C γ).toEuclideanLin

theorem worstCasePushforward_def (P₀ : Measure (EuclideanSpace ℝ ι_x))
    (C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    worstCasePushforward P₀ C γ = P₀.map (worstCaseLinearMatrix C γ).toEuclideanLin := rfl

@[simp, grind =]
theorem worstCasePushforward_apply (P₀ : Measure (EuclideanSpace ℝ ι_x))
    (C : Matrix ι_x ι_x ℝ) (γ : ℝ) (s : Set (EuclideanSpace ℝ ι_x)) :
    worstCasePushforward P₀ C γ s =
      P₀.map (worstCaseLinearMatrix C γ).toEuclideanLin s := rfl

/-- First-order algebraic multiplier condition `Tr(((γ (γ I - C)⁻¹ - I)² M₀)) = r²`
(`eq:opt_cond`). -/
@[expose] def worstCaseMultiplierEq (r : ℝ) (M₀ C : Matrix ι_x ι_x ℝ) (γ : ℝ) : Prop :=
  ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace = r ^ 2

theorem worstCaseMultiplierEq_def (r : ℝ) (M₀ C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    worstCaseMultiplierEq r M₀ C γ = (((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace = r ^ 2) := rfl

@[simp, grind =]
theorem worstCaseMultiplierEq_iff (r : ℝ) (M₀ C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    worstCaseMultiplierEq r M₀ C γ ↔
      ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace = r ^ 2 := Iff.rfl

end WorstCaseDefs

section MatrixAlgebra

variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]

/-- When `γ I - C ≻ 0`, `(γ I - C)⁻¹` is real symmetric. -/
theorem isSymm_smul_one_sub_inv {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) : (γ • 1 - C)⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hCγ.inv.isHermitian

/-- When `γ I - C ≻ 0`, `worstCaseLinearMatrix C γ = γ (γ I - C)⁻¹` is real symmetric. -/
theorem isSymm_worstCaseLinearMatrix {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) : (worstCaseLinearMatrix C γ).IsSymm := by
  rw [worstCaseLinearMatrix_def]
  exact (isSymm_smul_one_sub_inv hCγ).smul γ

/-- Identity `γ (γ I - C)⁻¹ - I = (γ I - C)⁻¹ C` when `γ I - C ≻ 0`. -/
theorem worstCaseLinearMatrix_sub_one_eq_inv_mul {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    γ • (γ • 1 - C)⁻¹ - 1 = (γ • 1 - C)⁻¹ * C := by
  set Cγ : Matrix ι_x ι_x ℝ := γ • 1 - C
  have hdet : IsUnit Cγ.det := (Matrix.isUnit_iff_isUnit_det Cγ).mp hCγ.isUnit
  have hC_eq : C = γ • 1 - Cγ := by simp [Cγ]
  calc
    γ • Cγ⁻¹ - 1 = Cγ⁻¹ * (γ • 1) - Cγ⁻¹ * Cγ := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul Cγ hdet]
    _ = Cγ⁻¹ * (γ • 1 - Cγ) := (Matrix.mul_sub _ _ _).symm
    _ = Cγ⁻¹ * C := by rw [← hC_eq]

/-- Identity `γ (γ I - C)⁻¹ - I = C (γ I - C)⁻¹` when `γ I - C ≻ 0`. -/
theorem worstCaseLinearMatrix_sub_one_eq_mul_inv {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    γ • (γ • 1 - C)⁻¹ - 1 = C * (γ • 1 - C)⁻¹ := by
  set Cγ : Matrix ι_x ι_x ℝ := γ • 1 - C
  have hdet : IsUnit Cγ.det := (Matrix.isUnit_iff_isUnit_det Cγ).mp hCγ.isUnit
  have hC_eq : C = γ • 1 - Cγ := by simp [Cγ]
  calc
    γ • Cγ⁻¹ - 1 = (γ • 1) * Cγ⁻¹ - Cγ * Cγ⁻¹ := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_nonsing_inv Cγ hdet]
    _ = (γ • 1 - Cγ) * Cγ⁻¹ := (Matrix.sub_mul _ _ _).symm
    _ = C * Cγ⁻¹ := by rw [← hC_eq]

/-- Commutation `(γ I - C)⁻¹ * C = C * (γ I - C)⁻¹` when `γ I - C ≻ 0`. -/
theorem smul_one_sub_inv_mul_comm {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    (γ • 1 - C)⁻¹ * C = C * (γ • 1 - C)⁻¹ :=
  (worstCaseLinearMatrix_sub_one_eq_inv_mul hCγ).symm.trans
    (worstCaseLinearMatrix_sub_one_eq_mul_inv hCγ)

/-- Identity `(γ (γ I - C)⁻¹ - I)² = C² (γ I - C)⁻¹ ²` when `γ I - C ≻ 0`. -/
theorem worstCaseLinearMatrix_sub_one_sq_eq {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    (γ • (γ • 1 - C)⁻¹ - 1) ^ 2 = C ^ 2 * (γ • 1 - C)⁻¹ ^ 2 := by
  set Cγ : Matrix ι_x ι_x ℝ := γ • 1 - C
  have hcomm : Cγ⁻¹ * C = C * Cγ⁻¹ := smul_one_sub_inv_mul_comm hCγ
  rw [sq, worstCaseLinearMatrix_sub_one_eq_mul_inv hCγ]
  calc
    (C * Cγ⁻¹) * (C * Cγ⁻¹) = C * ((Cγ⁻¹ * C) * Cγ⁻¹) := by simp [Matrix.mul_assoc]
    _ = C * ((C * Cγ⁻¹) * Cγ⁻¹) := by rw [hcomm]
    _ = (C * C) * (Cγ⁻¹ * Cγ⁻¹) := by simp [Matrix.mul_assoc]
    _ = C ^ 2 * Cγ⁻¹ ^ 2 := by rw [← sq, ← sq]

end MatrixAlgebra

/-! ### Section 2: Feasibility, Moments, and Expectation Identities for `P^\star` -/

section PushforwardProperties

variable {ι_x : Type*} [Fintype ι_x]

private lemma integrable_coord_mul_id {P₀ : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (k l : ι_x) :
    Integrable (fun w : EuclideanSpace ℝ ι_x ↦ w.ofLp k * w.ofLp l) P₀ := by
  have hk : MemLp (fun w : EuclideanSpace ℝ ι_x ↦ w.ofLp k) 2 P₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hP₀.memLp_id
  have hl : MemLp (fun w : EuclideanSpace ℝ ι_x ↦ w.ofLp l) 2 P₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hP₀.memLp_id
  exact hk.integrable_mul hl

variable [DecidableEq ι_x]

/-- `P^\star = worstCasePushforward P₀ C γ` is a probability measure whenever `P₀` is. -/
theorem isProbabilityMeasure_worstCasePushforward
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    IsProbabilityMeasure (worstCasePushforward P₀ C γ) := by
  rw [worstCasePushforward_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (worstCaseLinearMatrix C γ).toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable).mpr
    inferInstance

/-- `P^\star = worstCasePushforward P₀ C γ` has finite second moment whenever `P₀` does. -/
theorem hasFiniteMoment_worstCasePushforward
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (C : Matrix ι_x ι_x ℝ) (γ : ℝ) :
    TauCeti.HasFiniteMoment 2 (worstCasePushforward P₀ C γ) := by
  have : IsProbabilityMeasure (worstCasePushforward P₀ C γ) :=
    isProbabilityMeasure_worstCasePushforward C γ
  let T : EuclideanSpace ℝ ι_x →L[ℝ] EuclideanSpace ℝ ι_x :=
    (worstCaseLinearMatrix C γ).toEuclideanLin.toContinuousLinearMap
  have hd : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ ι_x ↦ edist (0 : EuclideanSpace ℝ ι_x) y)
      (worstCasePushforward P₀ C γ) :=
    (continuous_const.edist continuous_id).aestronglyMeasurable
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist hd, worstCasePushforward_def,
    memLp_map_measure_iff hd T.measurable.aemeasurable]
  have hT : MemLp (fun w : EuclideanSpace ℝ ι_x ↦ T w) 2 P₀ := T.comp_memLp' hP₀.memLp_id
  have heq : ((fun y : EuclideanSpace ℝ ι_x ↦ edist (0 : EuclideanSpace ℝ ι_x) y) ∘
      ⇑(worstCaseLinearMatrix C γ).toEuclideanLin) = fun w ↦ (‖T w‖₊ : ℝ≥0∞) :=
    funext fun w ↦ by simp [T, edist_zero_left]
  rw [heq]
  exact hT.eNorm

/-- Second-moment matrix of `P^\star`: `𝔼_{P^\star}[w^\star {w^\star}ᵀ] = A_γ M₀ A_γ` when
`γ I - C ≻ 0`. -/
theorem secondMomentMatrix_worstCasePushforward
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    ProbabilityTheory.secondMomentMatrix (worstCasePushforward P₀ C γ) id =
      worstCaseLinearMatrix C γ * ProbabilityTheory.secondMomentMatrix P₀ id *
        worstCaseLinearMatrix C γ := by
  set A : Matrix ι_x ι_x ℝ := worstCaseLinearMatrix C γ
  have hA_symm : A.IsSymm := isSymm_worstCaseLinearMatrix hCγ
  let T : EuclideanSpace ℝ ι_x →L[ℝ] EuclideanSpace ℝ ι_x :=
    A.toEuclideanLin.toContinuousLinearMap
  ext i j
  rw [ProbabilityTheory.secondMomentMatrix_apply, worstCasePushforward_def]
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ ι_x ↦ (id y).ofLp i * (id y).ofLp j) (P₀.map T) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable
  change ∫ ω : EuclideanSpace ℝ ι_x, (id ω).ofLp i * (id ω).ofLp j ∂(P₀.map T) = _
  rw [integral_map T.measurable.aemeasurable hmeas]
  have hpt : (fun w : EuclideanSpace ℝ ι_x ↦ (id (T w)).ofLp i * (id (T w)).ofLp j) =
      fun w ↦ ∑ p : ι_x × ι_x, A i p.1 * A j p.2 * (w.ofLp p.1 * w.ofLp p.2) := by
    ext w
    change (A.toEuclideanLin w).ofLp i * (A.toEuclideanLin w).ofLp j = _
    simp only [Fintype.sum_prod_type, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun p _ ↦ (integrable_coord_mul_id hP₀ p.1 p.2).const_mul _]
  simp only [Fintype.sum_prod_type, integral_const_mul, Matrix.mul_apply,
    ProbabilityTheory.secondMomentMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hAjk : A j k = A k j := (congrFun (congrFun hA_symm.eq j) k).symm
  simp only [id_eq]
  rw [hAjk]; ring

/-- Expected quadratic objective under `P^\star`:
`𝔼_{P^\star}[wᵀ C w] = γ² Tr((γ I - C)⁻¹ M₀ (γ I - C)⁻¹ C)`. -/
theorem integral_quadForm_worstCasePushforward
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂(worstCasePushforward P₀ C γ) =
      γ ^ 2 * ((γ • 1 - C)⁻¹ * ProbabilityTheory.secondMomentMatrix P₀ id *
        (γ • 1 - C)⁻¹ * C).trace := by
  have : IsProbabilityMeasure (worstCasePushforward P₀ C γ) :=
    isProbabilityMeasure_worstCasePushforward C γ
  have hPstar : TauCeti.HasFiniteMoment 2 (worstCasePushforward P₀ C γ) :=
    hasFiniteMoment_worstCasePushforward hP₀ C γ
  rw [integral_quadForm_eq_trace_mul_secondMomentMatrix hPstar C,
    secondMomentMatrix_worstCasePushforward hP₀ hCγ, worstCaseLinearMatrix_def]
  set Cγ : Matrix ι_x ι_x ℝ := γ • 1 - C
  set M₀ : Matrix ι_x ι_x ℝ := ProbabilityTheory.secondMomentMatrix P₀ id
  have hmat : C * ((γ • Cγ⁻¹) * M₀ * (γ • Cγ⁻¹)) =
      γ ^ 2 • (C * (Cγ⁻¹ * M₀ * Cγ⁻¹)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← sq]
  rw [hmat, Matrix.trace_smul, Matrix.trace_mul_comm C (Cγ⁻¹ * M₀ * Cγ⁻¹), smul_eq_mul]

/-- Expected squared transport distance under the linear map `w ↦ A_γ w`:
`∫ ‖A_γ w - w‖² dP₀ = Tr(((γ (γ I - C)⁻¹ - I)² M₀))`. -/
theorem integral_norm_worstCaseLinearMatrix_sub_sq
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - C).PosDef) :
    ∫ w : EuclideanSpace ℝ ι_x,
        ‖(worstCaseLinearMatrix C γ).toEuclideanLin w - w‖ ^ 2 ∂P₀ =
      ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * ProbabilityTheory.secondMomentMatrix P₀ id).trace := by
  set B : Matrix ι_x ι_x ℝ := worstCaseLinearMatrix C γ - 1
  have hB_symm : B.IsSymm := (isSymm_worstCaseLinearMatrix hCγ).sub Matrix.isSymm_one
  have hpt : (fun w : EuclideanSpace ℝ ι_x ↦
      ‖(worstCaseLinearMatrix C γ).toEuclideanLin w - w‖ ^ 2) =
      fun w ↦ ‖B.toEuclideanLin (id w)‖ ^ 2 := by
    ext w; congr 1
    refine congrArg norm (WithLp.ofLp_injective 2 ?_)
    simp [B]
  rw [hpt, ProbabilityTheory.integral_norm_mulVec_sq hP₀.memLp_id B, hB_symm.eq, ← sq]
  rfl

/-- Type-2 Wasserstein distance upper bound `W_2(P^\star, P₀) ≤ r` whenever `0 ≤ r` and
`Tr(((γ (γ I - C)⁻¹ - I)² M₀)) ≤ r²`. -/
theorem wassersteinEDist_worstCasePushforward_le
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} {γ r : ℝ}
    (hr : 0 ≤ r) (hCγ : (γ • 1 - C).PosDef)
    (hle : ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * ProbabilityTheory.secondMomentMatrix P₀ id).trace ≤
      r ^ 2) :
    TauCeti.wassersteinEDist 2 (worstCasePushforward P₀ C γ) P₀ ≤ ENNReal.ofReal r := by
  let T : EuclideanSpace ℝ ι_x →L[ℝ] EuclideanSpace ℝ ι_x :=
    (worstCaseLinearMatrix C γ).toEuclideanLin.toContinuousLinearMap
  have hd : Measurable
      (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ edist z.1 z.2) :=
    (continuous_fst.edist continuous_snd).measurable
  rw [TauCeti.wassersteinEDist_comm hd, worstCasePushforward_def]
  refine (TauCeti.wassersteinEDist_map_le hd T.measurable.aemeasurable 2).trans ?_
  have hint : Integrable (fun w : EuclideanSpace ℝ ι_x ↦ ‖T w - w‖ ^ 2) P₀ := by
    have hdiff : MemLp (fun w : EuclideanSpace ℝ ι_x ↦ T w - w) 2 P₀ :=
      (T.comp_memLp' hP₀.memLp_id).sub hP₀.memLp_id
    exact hdiff.norm.integrable_sq
  have hsq : eLpNorm (fun w : EuclideanSpace ℝ ι_x ↦ edist w (T w)) 2 P₀ ^ 2 ≤
      ENNReal.ofReal r ^ 2 := by
    have hcongr : (fun w : EuclideanSpace ℝ ι_x ↦ ENNReal.ofReal (‖T w - w‖ ^ 2)) =
        fun w ↦ ‖edist w (T w)‖ₑ ^ 2 :=
      funext fun w ↦ by
        rw [eNorm_eq_self, edist_comm, edist_dist, dist_eq_norm,
          ENNReal.ofReal_pow (norm_nonneg _)]
    have hlp : ∫⁻ w, ENNReal.ofReal (‖T w - w‖ ^ 2) ∂P₀ =
        eLpNorm (fun w : EuclideanSpace ℝ ι_x ↦ edist w (T w)) 2 P₀ ^ 2 := by
      rw [hcongr]
      simpa using TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (by decide : (2 : ℕ) ≠ 0)
        (continuous_id.edist T.continuous).aestronglyMeasurable
    rw [← hlp, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_pow hr]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [T, ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap'] using
      (integral_norm_worstCaseLinearMatrix_sub_sq hP₀ hCγ).le.trans hle
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    (by simpa [ENNReal.rpow_two] using hsq)

/-- Feasibility of `P^\star`:
`worstCasePushforward P₀ C γ ∈ Optimization.wassersteinMomentBall 2 P₀ r`
when `0 ≤ r`, `γ I - C ≻ 0`, and `Tr(((γ (γ I - C)⁻¹ - I)² M₀)) ≤ r²`. -/
theorem mem_wassersteinMomentBall_worstCasePushforward
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} {γ r : ℝ}
    (hr : 0 ≤ r) (hCγ : (γ • 1 - C).PosDef)
    (hle : ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * ProbabilityTheory.secondMomentMatrix P₀ id).trace ≤
      r ^ 2) :
    worstCasePushforward P₀ C γ ∈ Optimization.wassersteinMomentBall 2 P₀ r :=
  mem_wassersteinAmbiguityBall_euclidean_iff.mpr
    ⟨isProbabilityMeasure_worstCasePushforward C γ,
      hasFiniteMoment_worstCasePushforward hP₀ C γ,
      wassersteinEDist_worstCasePushforward_le hP₀ hr hCγ hle⟩

end PushforwardProperties

/-! ### Section 3: Dual Objective Derivatives, Strict Convexity, and Existence & Uniqueness -/

section DualConvexityAndRoot

variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]

/-- Algebraic decomposition `g(γ) = γ r² + Tr(M₀ C) + Tr(M₀ C² (γ I - C)⁻¹)` when
`γ I - C ≻ 0`. -/
theorem quadDualObjective_eq_add_trace_sq_inv (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} {γ : ℝ} (hCγ : (γ • 1 - C).PosDef) :
    quadDualObjective r M₀ C γ =
      γ * r ^ 2 + (M₀ * C).trace + (M₀ * C ^ 2 * (γ • 1 - C)⁻¹).trace := by
  set Cγ : Matrix ι_x ι_x ℝ := γ • 1 - C
  have hmat : γ ^ 2 • Cγ⁻¹ = γ • 1 + C + C ^ 2 * Cγ⁻¹ := by
    have h1 : γ • Cγ⁻¹ = 1 + C * Cγ⁻¹ := by
      have hsub : γ • Cγ⁻¹ - 1 = C * Cγ⁻¹ := worstCaseLinearMatrix_sub_one_eq_mul_inv hCγ
      calc
        γ • Cγ⁻¹ = (γ • Cγ⁻¹ - 1) + 1 := (sub_add_cancel _ _).symm
        _ = 1 + C * Cγ⁻¹ := by rw [hsub, add_comm]
    calc
      γ ^ 2 • Cγ⁻¹ = γ • (γ • Cγ⁻¹) := by rw [sq, mul_smul]
      _ = γ • (1 + C * Cγ⁻¹) := by rw [h1]
      _ = γ • 1 + C * (γ • Cγ⁻¹) := by rw [smul_add, Matrix.mul_smul]
      _ = γ • 1 + C * (1 + C * Cγ⁻¹) := by rw [h1]
      _ = γ • 1 + C + C ^ 2 * Cγ⁻¹ := by
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← sq, add_assoc]
  have htr : γ ^ 2 * (M₀ * Cγ⁻¹).trace =
      γ * M₀.trace + (M₀ * C).trace + (M₀ * C ^ 2 * Cγ⁻¹).trace := by
    calc
      γ ^ 2 * (M₀ * Cγ⁻¹).trace = (M₀ * (γ ^ 2 • Cγ⁻¹)).trace := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (M₀ * (γ • 1 + C + C ^ 2 * Cγ⁻¹)).trace := by rw [hmat]
      _ = (M₀ * (γ • 1) + M₀ * C + M₀ * C ^ 2 * Cγ⁻¹).trace := by
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc]
      _ = γ * M₀.trace + (M₀ * C).trace + (M₀ * C ^ 2 * Cγ⁻¹).trace := by
        rw [Matrix.trace_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]
  rw [quadDualObjective_def]
  change γ * (r ^ 2 - M₀.trace) + γ ^ 2 * (M₀ * Cγ⁻¹).trace = _
  rw [htr]; ring

private lemma eigenvectorUnitary_mul_transpose_self {C : Matrix ι_x ι_x ℝ}
    (hC_herm : C.IsHermitian) :
    (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) *
      (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)ᵀ = 1 := by
  have h : (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) *
      star (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) = 1 :=
    Unitary.coe_mul_star_self hC_herm.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma transpose_eigenvectorUnitary_mul_self {C : Matrix ι_x ι_x ℝ}
    (hC_herm : C.IsHermitian) :
    (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)ᵀ *
      (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) = 1 := by
  have h : star (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) *
      (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) = 1 :=
    Unitary.coe_star_mul_self hC_herm.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma spectral_theorem_real {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian) :
    C = (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) *
      Matrix.diagonal hC_herm.eigenvalues *
      (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)ᵀ := by
  have h := hC_herm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  convert h using 2
  ext i; simp

private lemma smul_one_sub_inv_spectral {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian)
    {γ : ℝ} (hγ : ∀ k : ι_x, γ - hC_herm.eigenvalues k ≠ 0) :
    (γ • 1 - C)⁻¹ =
      (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) *
        Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹) *
        (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)ᵀ := by
  set U : Matrix ι_x ι_x ℝ := (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)
  have hUU : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hC_herm
  have hUtU : Uᵀ * U = 1 := transpose_eigenvectorUnitary_mul_self hC_herm
  have hCγ_eq : γ • 1 - C = U * Matrix.diagonal (fun k ↦ γ - hC_herm.eigenvalues k) * Uᵀ := by
    have hspec := spectral_theorem_real hC_herm
    calc
      γ • 1 - C = γ • (U * Uᵀ) - U * Matrix.diagonal hC_herm.eigenvalues * Uᵀ := by
        conv_lhs => rw [← hUU, hspec]
      _ = U * (γ • (1 : Matrix ι_x ι_x ℝ)) * Uᵀ -
          U * Matrix.diagonal hC_herm.eigenvalues * Uᵀ := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = U * Matrix.diagonal (fun k ↦ γ - hC_herm.eigenvalues k) * Uᵀ := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  refine Matrix.inv_eq_right_inv ?_
  rw [hCγ_eq]
  calc
    (U * Matrix.diagonal (fun k ↦ γ - hC_herm.eigenvalues k) * Uᵀ) *
        (U * Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹) * Uᵀ)
      = U * (Matrix.diagonal (fun k ↦ γ - hC_herm.eigenvalues k) * (Uᵀ * U) *
          Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun k ↦ γ - hC_herm.eigenvalues k) *
          Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹)) * Uᵀ := by
        rw [hUtU, Matrix.mul_one]
    _ = U * 1 * Uᵀ := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hγ i)]
        · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hUU]

private lemma trace_mul_eigenvector_diagonal (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian) (w : ι_x → ℝ) :
    (M₀ * ((hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ) * Matrix.diagonal w *
      (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)ᵀ)).trace =
      ∑ k : ι_x, ((hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ
        (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp)) * w k := by
  set U : Matrix ι_x ι_x ℝ := (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)
  have hcyc : (M₀ * (U * Matrix.diagonal w * Uᵀ)).trace =
      ((Uᵀ * M₀ * U) * Matrix.diagonal w).trace := by
    rw [← Matrix.mul_assoc M₀ (U * Matrix.diagonal w) Uᵀ,
      Matrix.trace_mul_comm (M₀ * (U * Matrix.diagonal w)) Uᵀ]
    simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (∑ x, U i k * M₀ i x * U x k * w k)
        = (∑ x, U i k * (M₀ i x * U x k)) * w k := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (U i k * ∑ x, M₀ i x * U x k) * w k := by rw [← Finset.mul_sum]
    _ = ((hC_herm.eigenvectorBasis k).ofLp i *
          ∑ x, M₀ i x * (hC_herm.eigenvectorBasis k).ofLp x) * w k := by
        simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma trace_mul_sq_inv_pow_eq_sum (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian)
    {γ : ℝ} (hγ : ∀ k : ι_x, γ - hC_herm.eigenvalues k ≠ 0) (m : ℕ) :
    (M₀ * C ^ 2 * (γ • 1 - C)⁻¹ ^ m).trace =
      ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 *
        ((hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ
          (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp))) /
        (γ - hC_herm.eigenvalues k) ^ m := by
  set U : Matrix ι_x ι_x ℝ := (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)
  have hUU : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hC_herm
  have hUtU : Uᵀ * U = 1 := transpose_eigenvectorUnitary_mul_self hC_herm
  have hC2 : C ^ 2 = U * Matrix.diagonal (fun k ↦ (hC_herm.eigenvalues k) ^ 2) * Uᵀ := by
    have hspec := spectral_theorem_real hC_herm
    rw [sq]
    conv_lhs => rw [hspec]
    calc
      (U * Matrix.diagonal hC_herm.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal hC_herm.eigenvalues * Uᵀ)
        = U * (Matrix.diagonal hC_herm.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal hC_herm.eigenvalues) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hC_herm.eigenvalues *
            Matrix.diagonal hC_herm.eigenvalues) * Uᵀ := by rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun k ↦ (hC_herm.eigenvalues k) ^ 2) * Uᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]
  have hinv_pow : (γ • 1 - C)⁻¹ ^ m =
      U * Matrix.diagonal (fun k ↦ ((γ - hC_herm.eigenvalues k)⁻¹) ^ m) * Uᵀ := by
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUU]
    | succ m ihm =>
      rw [pow_succ, ihm, smul_one_sub_inv_spectral hC_herm hγ]
      calc
        (U * Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ m) * Uᵀ) *
            (U * Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ m) * (Uᵀ * U) *
              Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ m) *
              Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ (m + 1)) * Uᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [pow_succ]
            · simp [hij]
  have hprod : C ^ 2 * (γ • 1 - C)⁻¹ ^ m =
      U * Matrix.diagonal (fun k ↦ (hC_herm.eigenvalues k) ^ 2 /
        (γ - hC_herm.eigenvalues k) ^ m) * Uᵀ := by
    rw [hC2, hinv_pow]
    calc
      (U * Matrix.diagonal (fun k ↦ hC_herm.eigenvalues k ^ 2) * Uᵀ) *
          (U * Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ m) * Uᵀ)
        = U * (Matrix.diagonal (fun k ↦ hC_herm.eigenvalues k ^ 2) * (Uᵀ * U) *
            Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ m)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ hC_herm.eigenvalues k ^ 2) *
            Matrix.diagonal (fun k ↦ (γ - hC_herm.eigenvalues k)⁻¹ ^ m)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun k ↦ hC_herm.eigenvalues k ^ 2 /
            (γ - hC_herm.eigenvalues k) ^ m) * Uᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [div_eq_mul_inv, inv_pow]
          · simp [hij]
  rw [Matrix.mul_assoc, hprod, trace_mul_eigenvector_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Spectral decomposition of `Tr(M₀ C² (γ I - C)⁻¹)` in the eigenbasis of `C`. -/
theorem trace_mul_sq_inv_eq_sum_eigenvalues (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian)
    {γ : ℝ} (hγ : ∀ k : ι_x, γ - hC_herm.eigenvalues k ≠ 0) :
    (M₀ * C ^ 2 * (γ • 1 - C)⁻¹).trace =
      ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 *
        ((hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ
          (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp))) /
        (γ - hC_herm.eigenvalues k) := by
  simpa using trace_mul_sq_inv_pow_eq_sum M₀ hC_herm hγ 1

/-- Spectral decomposition of `Tr((γ (γ I - C)⁻¹ - I)² M₀)` in the eigenbasis of `C`. -/
theorem trace_sub_one_sq_mul_eq_sum_eigenvalues (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian)
    {γ : ℝ} (hCγ : (γ • 1 - C).PosDef)
    (hγ : ∀ k : ι_x, γ - hC_herm.eigenvalues k ≠ 0) :
    ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace =
      ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 *
        ((hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ
          (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp))) /
        (γ - hC_herm.eigenvalues k) ^ 2 := by
  rw [worstCaseLinearMatrix_sub_one_sq_eq hCγ,
    Matrix.trace_mul_comm (C ^ 2 * (γ • 1 - C)⁻¹ ^ 2) M₀, ← Matrix.mul_assoc]
  exact trace_mul_sq_inv_pow_eq_sum M₀ hC_herm hγ 2

/-- Spectral decomposition of `Tr(M₀ C² (γ I - C)⁻³)` in the eigenbasis of `C`. -/
theorem trace_mul_sq_inv_cube_eq_sum_eigenvalues (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian)
    {γ : ℝ} (hγ : ∀ k : ι_x, γ - hC_herm.eigenvalues k ≠ 0) :
    (M₀ * C ^ 2 * (γ • 1 - C)⁻¹ ^ 3).trace =
      ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 *
        ((hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ
          (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp))) /
        (γ - hC_herm.eigenvalues k) ^ 3 :=
  trace_mul_sq_inv_pow_eq_sum M₀ hC_herm hγ 3

variable [Nonempty ι_x]

private lemma sub_eigenvalue_pos_of_gt_maxEigenvalue {C : Matrix ι_x ι_x ℝ}
    (hC_herm : C.IsHermitian) {γ : ℝ} (hγ : hC_herm.maxEigenvalue < γ) (k : ι_x) :
    0 < γ - hC_herm.eigenvalues k :=
  sub_pos.mpr ((hC_herm.eigenvalues_le_maxEigenvalue k).trans_lt hγ)

private lemma hasDerivAt_term_div_sub (a lam γ : ℝ) (hne : γ - lam ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ a / (x - lam)) (-a / (γ - lam) ^ 2) γ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - lam) 1 γ := (hasDerivAt_id γ).sub_const lam
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - lam)⁻¹) (-1 / (γ - lam) ^ 2) γ := h1.inv hne
  simpa [div_eq_mul_inv, neg_div] using h2.const_mul a

private lemma hasDerivAt_term_div_sub_sq (a lam γ : ℝ) (hne : γ - lam ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ a / (x - lam) ^ 2) (-2 * a / (γ - lam) ^ 3) γ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - lam) 1 γ := (hasDerivAt_id γ).sub_const lam
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - lam) ^ 2) (2 * (γ - lam)) γ := by
    convert h1.fun_pow 2 using 1
    simp only [Nat.cast_ofNat, mul_one]; ring
  have hsq_ne : (γ - lam) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have h3 : HasDerivAt (fun x : ℝ ↦ ((x - lam) ^ 2)⁻¹)
      (-(2 * (γ - lam)) / ((γ - lam) ^ 2) ^ 2) γ := h2.inv hsq_ne
  have h4 := h3.const_mul a
  have halg : a * (-(2 * (γ - lam)) / ((γ - lam) ^ 2) ^ 2) = -2 * a / (γ - lam) ^ 3 := by
    field_simp [hne]
  rw [halg] at h4
  exact h4

/-- First derivative of `quadDualObjective r M₀ C` on `(λ_max(C), ∞)`:
`g'(γ) = r² - Tr(((γ (γ I - C)⁻¹ - I)² M₀))` (`Reformulation.tex:156`). -/
theorem hasDerivAt_quadDualObjective (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) {γ : ℝ}
    (hγ : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ) :
    HasDerivAt (quadDualObjective r M₀ C)
      (r ^ 2 - ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace) γ := by
  have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  let d : ι_x → ℝ := fun k ↦
    (hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp)
  let G : ℝ → ℝ := fun x ↦ x * r ^ 2 + (M₀ * C).trace +
    ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 * d k) / (x - hC_herm.eigenvalues k)
  have hev : quadDualObjective r M₀ C =ᶠ[𝓝 γ] G := by
    filter_upwards [Ioi_mem_nhds hγ] with x hx
    have hCx : (x • 1 - C).PosDef := (posDef_smul_one_sub_iff hC x).mpr hx
    rw [quadDualObjective_eq_add_trace_sq_inv r M₀ hCx,
      trace_mul_sq_inv_eq_sum_eigenvalues M₀ hC_herm
        fun k ↦ (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hx k).ne']
  have hlin : HasDerivAt (fun x : ℝ ↦ x * r ^ 2 + (M₀ * C).trace) (r ^ 2) γ := by
    simpa using ((hasDerivAt_id γ).mul_const (r ^ 2)).add_const (M₀ * C).trace
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 * d k) /
        (x - hC_herm.eigenvalues k))
      (∑ k : ι_x, -((hC_herm.eigenvalues k) ^ 2 * d k) /
        (γ - hC_herm.eigenvalues k) ^ 2) γ :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_term_div_sub _ _ γ
      (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).ne'
  have hG : HasDerivAt G
      (r ^ 2 - ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 * d k) /
        (γ - hC_herm.eigenvalues k) ^ 2) γ := by
    convert hlin.add hsum using 1
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, neg_div]
  have hCγ : (γ • 1 - C).PosDef := (posDef_smul_one_sub_iff hC γ).mpr hγ
  rw [trace_sub_one_sq_mul_eq_sum_eigenvalues M₀ hC_herm hCγ
    fun k ↦ (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).ne']
  exact hG.congr_of_eventuallyEq hev

/-- Derivative formula `deriv (quadDualObjective r M₀ C) γ = r² - Tr(((γ (γ I - C)⁻¹ - I)² M₀))`
for `γ > λ_max(C)`. -/
theorem deriv_quadDualObjective_eq (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) {γ : ℝ}
    (hγ : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ) :
    deriv (quadDualObjective r M₀ C) γ =
      r ^ 2 - ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace :=
  (hasDerivAt_quadDualObjective r M₀ hC hγ).deriv

/-- Second derivative of `quadDualObjective r M₀ C` on `(λ_max(C), ∞)`:
`g''(γ) = 2 Tr(M₀ C² (γ I - C)⁻³)` (`Reformulation.tex:149`). -/
theorem hasDerivAt_deriv_quadDualObjective (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm) {γ : ℝ}
    (hγ : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ) :
    HasDerivAt (deriv (quadDualObjective r M₀ C))
      (2 * (M₀ * C ^ 2 * (γ • 1 - C)⁻¹ ^ 3).trace) γ := by
  have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  let d : ι_x → ℝ := fun k ↦
    (hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp)
  let G' : ℝ → ℝ := fun x ↦ r ^ 2 -
    ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 * d k) / (x - hC_herm.eigenvalues k) ^ 2
  have hev : deriv (quadDualObjective r M₀ C) =ᶠ[𝓝 γ] G' := by
    filter_upwards [Ioi_mem_nhds hγ] with x hx
    have hCx : (x • 1 - C).PosDef := (posDef_smul_one_sub_iff hC x).mpr hx
    rw [deriv_quadDualObjective_eq r M₀ hC hx,
      trace_sub_one_sq_mul_eq_sum_eigenvalues M₀ hC_herm hCx
        fun k ↦ (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hx k).ne']
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 * d k) /
        (x - hC_herm.eigenvalues k) ^ 2)
      (∑ k : ι_x, -2 * ((hC_herm.eigenvalues k) ^ 2 * d k) /
        (γ - hC_herm.eigenvalues k) ^ 3) γ :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_term_div_sub_sq _ _ γ
      (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).ne'
  have hG' : HasDerivAt G'
      (2 * ∑ k : ι_x, ((hC_herm.eigenvalues k) ^ 2 * d k) /
        (γ - hC_herm.eigenvalues k) ^ 3) γ := by
    convert (hasDerivAt_const γ (r ^ 2)).sub hsum using 1
    rw [zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [trace_mul_sq_inv_cube_eq_sum_eigenvalues M₀ hC_herm
    fun k ↦ (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).ne']
  exact hG'.congr_of_eventuallyEq hev

omit [Nonempty ι_x] in
private lemma pos_dotProduct_eigenvectorBasis {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosDef)
    {C : Matrix ι_x ι_x ℝ} (hC_herm : C.IsHermitian) (k : ι_x) :
    0 < (hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ
      (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp) := by
  have hne : (hC_herm.eigenvectorBasis k).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hC_herm.eigenvectorBasis.norm_eq_one k
    rw [show hC_herm.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  simpa only [star_trivial] using hM₀.dotProduct_mulVec_pos hne

/-- Strict positivity `Tr(M₀ C² (γ I - C)⁻³) > 0` for `γ > λ_max(C)` when `M₀ ≻ 0` and
`λ_max(C) ≠ 0`. -/
theorem pos_trace_mul_sq_inv_cube {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosDef)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0)
    {γ : ℝ} (hγ : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ) :
    0 < (M₀ * C ^ 2 * (γ • 1 - C)⁻¹ ^ 3).trace := by
  have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  rw [trace_mul_sq_inv_cube_eq_sum_eigenvalues M₀ hC_herm
    fun k ↦ (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).ne']
  obtain ⟨k_max, hk_max⟩ := hC_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k_max, Finset.mem_univ k_max, ?_⟩
  · exact div_nonneg
      (mul_nonneg (sq_nonneg _) (pos_dotProduct_eigenvectorBasis hM₀ hC_herm k).le)
      (pow_nonneg (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).le 3)
  · refine div_pos (mul_pos ?_ (pos_dotProduct_eigenvectorBasis hM₀ hC_herm k_max))
      (pow_pos (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k_max) 3)
    rw [hk_max]; exact sq_pos_of_ne_zero hC_max

/-- Strict convexity of `quadDualObjective r M₀ C` on `(λ_max(C), ∞)` when `M₀ ≻ 0` and
`λ_max(C) ≠ 0` (`Reformulation.tex:147-151`). -/
theorem strictConvexOn_quadDualObjective (r : ℝ) {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosDef)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0) :
    StrictConvexOn ℝ (Set.Ioi (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue)
      (quadDualObjective r M₀ C) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi _) ?_ fun γ hγ ↦ ?_
  · exact fun γ hγ ↦ (hasDerivAt_quadDualObjective r M₀ hC hγ).continuousAt.continuousWithinAt
  · rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_quadDualObjective r M₀ hC hγ).deriv]
    exact mul_pos two_pos (pos_trace_mul_sq_inv_cube hM₀ hC hC_max hγ)

/-- Strict antitonicity of `γ ↦ Tr((γ (γ I - C)⁻¹ - I)² M₀)` on `(λ_max(C), ∞)` when `M₀ ≻ 0`
and `λ_max(C) ≠ 0`. -/
theorem strictAntiOn_worstCaseMultiplierLHS {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosDef)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0) :
    StrictAntiOn (fun γ : ℝ ↦ ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace)
      (Set.Ioi (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue) := by
  let f : ℝ → ℝ := fun γ ↦ ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace
  have hderiv : ∀ γ ∈ Set.Ioi (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue,
      HasDerivAt f (-2 * (M₀ * C ^ 2 * (γ • 1 - C)⁻¹ ^ 3).trace) γ := by
    intro γ hγ
    have h1 := hasDerivAt_deriv_quadDualObjective 0 M₀ hC hγ
    have heq : f =ᶠ[𝓝 γ] fun x : ℝ ↦ -deriv (quadDualObjective 0 M₀ C) x := by
      filter_upwards [Ioi_mem_nhds hγ] with x hx
      rw [deriv_quadDualObjective_eq 0 M₀ hC hx]; simp [f]
    convert h1.neg.congr_of_eventuallyEq heq using 1
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun γ hγ ↦ (hderiv γ hγ).continuousAt.continuousWithinAt) fun γ hγ ↦ ?_
  rw [interior_Ioi] at hγ
  rw [(hderiv γ hγ).deriv]
  linarith [pos_trace_mul_sq_inv_cube hM₀ hC hC_max hγ]

/-- Uniqueness of `γ > λ_max(C)` solving `worstCaseMultiplierEq r M₀ C γ` when `M₀ ≻ 0` and
`λ_max(C) ≠ 0`. -/
theorem unique_worstCaseMultiplierEq (r : ℝ) {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosDef)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0)
    {γ₁ γ₂ : ℝ} (hγ₁ : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ₁)
    (hγ₂ : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ₂)
    (heq₁ : worstCaseMultiplierEq r M₀ C γ₁) (heq₂ : worstCaseMultiplierEq r M₀ C γ₂) :
    γ₁ = γ₂ :=
  (strictAntiOn_worstCaseMultiplierLHS hM₀ hC hC_max).injOn hγ₁ hγ₂ (heq₁.trans heq₂.symm)

/-- Existence and uniqueness of `γ^\star > λ_max(C)` solving `worstCaseMultiplierEq r M₀ C γ^\star`
(`eq:opt_cond`) when `0 < r`, `M₀ ≻ 0`, and `0 < λ_max(C)` (`Reformulation.tex:152-158`). -/
theorem existsUnique_worstCaseMultiplierEq_of_maxEigenvalue_pos
    {r : ℝ} (hr : 0 < r) {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosDef)
    {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_pos : 0 < (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue) :
    ∃! γ : ℝ, (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γ ∧
      worstCaseMultiplierEq r M₀ C γ := by
  have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  set lam_max : ℝ := hC_herm.maxEigenvalue
  let d : ι_x → ℝ := fun k ↦
    (hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ (M₀ *ᵥ (hC_herm.eigenvectorBasis k).ofLp)
  let a : ι_x → ℝ := fun k ↦ (hC_herm.eigenvalues k) ^ 2 * d k
  let f : ℝ → ℝ := fun γ ↦ ((γ • (γ • 1 - C)⁻¹ - 1) ^ 2 * M₀).trace
  have ha_nonneg : ∀ k : ι_x, 0 ≤ a k := fun k ↦
    mul_nonneg (sq_nonneg _) (pos_dotProduct_eigenvectorBasis hM₀ hC_herm k).le
  have hf_sum : ∀ {γ : ℝ}, lam_max < γ →
      f γ = ∑ k : ι_x, a k / (γ - hC_herm.eigenvalues k) ^ 2 :=
    fun {γ} hγ ↦ trace_sub_one_sq_mul_eq_sum_eigenvalues M₀ hC_herm
      ((posDef_smul_one_sub_iff hC γ).mpr hγ)
      fun k ↦ (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hγ k).ne'
  obtain ⟨k_max, hk_max⟩ := hC_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hc_pos : 0 < a k_max := by
    dsimp only [a]; rw [hk_max]
    exact mul_pos (sq_pos_of_ne_zero hC_pos.ne') (pos_dotProduct_eigenvectorBasis hM₀ hC_herm k_max)
  let δ : ℝ := min 1 (Real.sqrt (a k_max / (r ^ 2 + 1)))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hc_pos (by positivity)))
  let γ₁ : ℝ := lam_max + δ
  have hγ₁_gt : lam_max < γ₁ := lt_add_of_pos_right lam_max hδ_pos
  have hf_γ₁ : r ^ 2 ≤ f γ₁ := by
    rw [hf_sum hγ₁_gt]
    have hterm : a k_max / (γ₁ - hC_herm.eigenvalues k_max) ^ 2 ≤
        ∑ k : ι_x, a k / (γ₁ - hC_herm.eigenvalues k) ^ 2 :=
      Finset.single_le_sum (f := fun k : ι_x ↦ a k / (γ₁ - hC_herm.eigenvalues k) ^ 2)
        (fun k _ ↦ div_nonneg (ha_nonneg k) (sq_nonneg _)) (Finset.mem_univ k_max)
    have hδ_sq : δ ^ 2 ≤ a k_max / (r ^ 2 + 1) := by
      calc
        δ ^ 2 ≤ Real.sqrt (a k_max / (r ^ 2 + 1)) ^ 2 :=
          pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
        _ = a k_max / (r ^ 2 + 1) := Real.sq_sqrt (by positivity)
    have hdiff : γ₁ - hC_herm.eigenvalues k_max = δ := by dsimp [γ₁]; rw [hk_max]; ring
    have hdiv : r ^ 2 + 1 ≤ a k_max / (γ₁ - hC_herm.eigenvalues k_max) ^ 2 := by
      rw [hdiff, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      calc
        (r ^ 2 + 1) * δ ^ 2 ≤ (r ^ 2 + 1) * (a k_max / (r ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hδ_sq (by positivity)
        _ = a k_max := mul_div_cancel₀ _ (by positivity)
    linarith
  let S : ℝ := ∑ k : ι_x, a k
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ ha_nonneg k
  let γ₂ : ℝ := max γ₁ (lam_max + Real.sqrt (S / r ^ 2) + 1)
  have hγ₁_le_γ₂ : γ₁ ≤ γ₂ := le_max_left _ _
  have hγ₂_gt : lam_max < γ₂ := hγ₁_gt.trans_le hγ₁_le_γ₂
  have hf_γ₂ : f γ₂ ≤ r ^ 2 := by
    rw [hf_sum hγ₂_gt]
    have hdiff_ge : Real.sqrt (S / r ^ 2) + 1 ≤ γ₂ - lam_max := by
      have h := le_max_right γ₁ (lam_max + Real.sqrt (S / r ^ 2) + 1)
      dsimp only [γ₂]; linarith
    have hdiff_pos : 0 < γ₂ - lam_max := sub_pos.mpr hγ₂_gt
    have hsum_le : ∑ k : ι_x, a k / (γ₂ - hC_herm.eigenvalues k) ^ 2 ≤
        S / (γ₂ - lam_max) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine div_le_div_of_nonneg_left (ha_nonneg k) (sq_pos_of_pos hdiff_pos) ?_
      exact pow_le_pow_left₀ hdiff_pos.le
        (sub_le_sub_left (hC_herm.eigenvalues_le_maxEigenvalue k) γ₂) 2
    have hsq_ge : S / r ^ 2 ≤ (γ₂ - lam_max) ^ 2 := by
      calc
        S / r ^ 2 = Real.sqrt (S / r ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.sqrt (S / r ^ 2) + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
        _ ≤ (γ₂ - lam_max) ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
    have hdiv_le : S / (γ₂ - lam_max) ^ 2 ≤ r ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hdiff_pos)]
      calc
        S = (S / r ^ 2) * r ^ 2 := (div_mul_cancel₀ _ (sq_pos_of_pos hr).ne').symm
        _ ≤ (γ₂ - lam_max) ^ 2 * r ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg r)
        _ = r ^ 2 * (γ₂ - lam_max) ^ 2 := mul_comm _ _
    exact hsum_le.trans hdiv_le
  have hcont_Ioi : ContinuousOn f (Set.Ioi lam_max) := fun γ hγ ↦
    ((hasDerivAt_deriv_quadDualObjective 0 M₀ hC hγ).neg.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hγ] with x hx
          simp only [Pi.neg_apply]
          rw [deriv_quadDualObjective_eq 0 M₀ hC hx]; simp [f])).continuousAt.continuousWithinAt
  obtain ⟨γstar, hγstar_mem, hγstar_eq⟩ :=
    intermediate_value_Icc' hγ₁_le_γ₂
      (hcont_Ioi.mono fun x hx ↦ hγ₁_gt.trans_le hx.1) ⟨hf_γ₂, hf_γ₁⟩
  refine ⟨γstar, ⟨hγ₁_gt.trans_le hγstar_mem.1, hγstar_eq⟩, fun γ ⟨hγ, heq⟩ ↦ ?_⟩
  exact unique_worstCaseMultiplierEq r hM₀ hC hC_pos.ne' hγ (hγ₁_gt.trans_le hγstar_mem.1)
    heq hγstar_eq

end DualConvexityAndRoot

/-! ### Section 4: Main Theorem 3 (`thm:worst_dist`, `worst_dist`) -/

section MainTheorem

variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]

/-- Primal-dual objective equality `𝔼_{P^\star}[wᵀ C w] = g(γ^\star)` when `γ^\star I - C ≻ 0` and
`worstCaseMultiplierEq r M₀ C γ^\star` holds (`Reformulation.tex:165-175`). -/
theorem integral_quadForm_worstCasePushforward_eq_quadDualObjective
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} {C : Matrix ι_x ι_x ℝ} {γstar : ℝ}
    (hCγstar : (γstar • 1 - C).PosDef)
    (hopt : worstCaseMultiplierEq r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar) :
    ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂(worstCasePushforward P₀ C γstar) =
      quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar := by
  set Cγ : Matrix ι_x ι_x ℝ := γstar • 1 - C
  set M₀ : Matrix ι_x ι_x ℝ := ProbabilityTheory.secondMomentMatrix P₀ id
  rw [integral_quadForm_worstCasePushforward hP₀ hCγstar, quadDualObjective_def]
  have hr2 : r ^ 2 = ((γstar • Cγ⁻¹ - 1) ^ 2 * M₀).trace := hopt.symm
  have hexp : (γstar • Cγ⁻¹ - 1) ^ 2 * M₀ =
      γstar ^ 2 • (Cγ⁻¹ ^ 2 * M₀) - (2 * γstar) • (Cγ⁻¹ * M₀) + M₀ := by
    have hsq : (γstar • Cγ⁻¹ - 1) ^ 2 =
        γstar ^ 2 • Cγ⁻¹ ^ 2 - (2 * γstar) • Cγ⁻¹ + 1 := by
      ext i j
      rw [sq, sq Cγ⁻¹]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsq, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]
  have htr_r2 : r ^ 2 - M₀.trace =
      γstar ^ 2 * (Cγ⁻¹ ^ 2 * M₀).trace - 2 * γstar * (Cγ⁻¹ * M₀).trace := by
    rw [hr2, hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hcomm_tr : (M₀ * Cγ⁻¹).trace = (Cγ⁻¹ * M₀).trace := Matrix.trace_mul_comm M₀ Cγ⁻¹
  have hsub_id : Cγ⁻¹ * M₀ * (γstar • Cγ⁻¹ - 1) = Cγ⁻¹ * M₀ * Cγ⁻¹ * C := by
    change Cγ⁻¹ * M₀ * (γstar • (γstar • 1 - C)⁻¹ - 1) = Cγ⁻¹ * M₀ * Cγ⁻¹ * C
    rw [worstCaseLinearMatrix_sub_one_eq_inv_mul hCγstar]
    simp only [Cγ, Matrix.mul_assoc]
  have htr_rhs : γstar ^ 2 * (Cγ⁻¹ * M₀ * Cγ⁻¹ * C).trace =
      γstar ^ 2 * ((Cγ⁻¹ * M₀ * (γstar • Cγ⁻¹ - 1)).trace) := by
    rw [← hsub_id]
  have htr_expand : (Cγ⁻¹ * M₀ * (γstar • Cγ⁻¹ - 1)).trace =
      γstar * (Cγ⁻¹ ^ 2 * M₀).trace - (Cγ⁻¹ * M₀).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (Cγ⁻¹ * M₀) Cγ⁻¹, ← Matrix.mul_assoc, ← sq]
  rw [htr_rhs, htr_expand, htr_r2, hcomm_tr]
  ring

/-- **Theorem 3 (`thm:worst_dist`, `worst_dist`)**: under the assumptions of Theorem 2
(`strong_duality_quadratic`) and `γ^\star ≥ 0` satisfying `γ^\star I ≻ C` and `eq:opt_cond`,
the pushforward distribution `P^\star = (z ↦ γ^\star (γ^\star I - C)⁻¹ z)_# P₀` belongs to the
type-2 Wasserstein ambiguity ball and attains the supremum of the quadratic worst-case expectation
problem `eq:quadratic`. -/
theorem worst_dist [Nonempty ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (_hAC : P₀ ≪ volume)
    {r : ℝ} (hr : 0 < r) {C : Matrix ι_x ι_x ℝ} (_hC : C.IsSymm)
    (_hC_max : (Matrix.isHermitian_iff_isSymm.mpr _hC).maxEigenvalue ≠ 0)
    {γstar : ℝ} (hγstar : 0 ≤ γstar) (hCγstar : (γstar • 1 - C).PosDef)
    (hopt : worstCaseMultiplierEq r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar) :
    worstCasePushforward P₀ C γstar ∈ Optimization.wassersteinMomentBall 2 P₀ r ∧
      ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂(worstCasePushforward P₀ C γstar) =
        quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar ∧
      IsGreatest
        ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
          Optimization.wassersteinMomentBall 2 P₀ r)
        (∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)
          ∂(worstCasePushforward P₀ C γstar)) := by
  have hmem : worstCasePushforward P₀ C γstar ∈ Optimization.wassersteinMomentBall 2 P₀ r :=
    mem_wassersteinMomentBall_worstCasePushforward hP₀ hr.le hCγstar hopt.le
  have heq : ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)
      ∂(worstCasePushforward P₀ C γstar) =
      quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar :=
    integral_quadForm_worstCasePushforward_eq_quadDualObjective hP₀ hCγstar hopt
  refine ⟨hmem, heq, ⟨worstCasePushforward P₀ C γstar, hmem, rfl⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [heq]
  exact integral_quadForm_le_quadDualObjective hP₀ hr.le hP C hγstar hCγstar

/-- Corollary of `worst_dist`: the supremum in `eq:quadratic` equals `𝔼_{P^\star}[wᵀ C w]`. -/
theorem sSup_quadForm_eq_integral_worstCasePushforward [Nonempty ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume)
    {r : ℝ} (hr : 0 < r) {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ≠ 0)
    {γstar : ℝ} (hγstar : 0 ≤ γstar) (hCγstar : (γstar • 1 - C).PosDef)
    (hopt : worstCaseMultiplierEq r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar) :
    sSup ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
        Optimization.wassersteinMomentBall 2 P₀ r) =
      ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂(worstCasePushforward P₀ C γstar) :=
  (worst_dist hP₀ hAC hr hC hC_max hγstar hCγstar hopt).2.2.csSup_eq

end MainTheorem

/-! ### Section 5: Extremality on the Wasserstein Ball Boundary (Gelbrich Lower Bound) -/

section BoundaryExtremality

variable {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]

private lemma single_dotProduct_mulVec_single (B : Matrix ι_x ι_x ℝ) (i j : ι_x) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (B *ᵥ Pi.single j 1) = B i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma trace_eq_sum_dotProduct_eigenvectorBasis {C : Matrix ι_x ι_x ℝ}
    (hC_herm : C.IsHermitian) (B : Matrix ι_x ι_x ℝ) :
    B.trace = ∑ k : ι_x,
      (hC_herm.eigenvectorBasis k).ofLp ⬝ᵥ (B *ᵥ (hC_herm.eigenvectorBasis k).ofLp) := by
  set U : Matrix ι_x ι_x ℝ := (hC_herm.eigenvectorUnitary : Matrix ι_x ι_x ℝ)
  have hUU : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hC_herm
  have htr : B.trace = (Uᵀ * B * U).trace := by
    rw [Matrix.trace_mul_comm (Uᵀ * B) U, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (∑ x, U i k * B i x * U x k)
        = U i k * ∑ x, B i x * U x k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (hC_herm.eigenvectorBasis k).ofLp i *
          ∑ x, B i x * (hC_herm.eigenvectorBasis k).ofLp x := by
        simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]

private lemma worstCaseLinearMatrix_mulVec_eigenvectorBasis {C : Matrix ι_x ι_x ℝ}
    (hC_herm : C.IsHermitian) {γ : ℝ} (hCγ_unit : IsUnit (γ • 1 - C))
    (hγ : ∀ k : ι_x, γ - hC_herm.eigenvalues k ≠ 0) (k : ι_x) :
    worstCaseLinearMatrix C γ *ᵥ (hC_herm.eigenvectorBasis k).ofLp =
      (γ / (γ - hC_herm.eigenvalues k)) • (hC_herm.eigenvectorBasis k).ofLp := by
  have hdet : IsUnit (γ • 1 - C).det := (Matrix.isUnit_iff_isUnit_det _).mp hCγ_unit
  have hCγ_v : (γ • 1 - C) *ᵥ (hC_herm.eigenvectorBasis k).ofLp =
      (γ - hC_herm.eigenvalues k) • (hC_herm.eigenvectorBasis k).ofLp := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hC_herm.mulVec_eigenvectorBasis k, sub_smul]
  have hinv_v : (γ • 1 - C)⁻¹ *ᵥ (hC_herm.eigenvectorBasis k).ofLp =
      (γ - hC_herm.eigenvalues k)⁻¹ • (hC_herm.eigenvectorBasis k).ofLp := by
    calc
      (γ • 1 - C)⁻¹ *ᵥ (hC_herm.eigenvectorBasis k).ofLp
        = (γ • 1 - C)⁻¹ *ᵥ ((γ - hC_herm.eigenvalues k)⁻¹ •
            ((γ - hC_herm.eigenvalues k) • (hC_herm.eigenvectorBasis k).ofLp)) := by
          rw [smul_smul, inv_mul_cancel₀ (hγ k), one_smul]
      _ = (γ - hC_herm.eigenvalues k)⁻¹ •
            ((γ • 1 - C)⁻¹ *ᵥ ((γ • 1 - C) *ᵥ (hC_herm.eigenvectorBasis k).ofLp)) := by
          rw [← hCγ_v, Matrix.mulVec_smul]
      _ = (γ - hC_herm.eigenvalues k)⁻¹ • (hC_herm.eigenvectorBasis k).ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (γ • 1 - C) hdet, Matrix.one_mulVec]
  rw [worstCaseLinearMatrix_def, Matrix.smul_mulVec, hinv_v, smul_smul, div_eq_mul_inv]

/-- Gelbrich-type coupling lower bound (`Reformulation.tex:179-181`): for every coupling `π` of
`P^\star = worstCasePushforward P₀ C γstar` and `P₀`, the expected squared Euclidean transport cost
satisfies `r² ≤ ∫ z, ‖z.1 - z.2‖² ∂π`. -/
theorem integral_norm_sub_sq_ge_of_isCoupling_worstCasePushforward
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    {γstar r : ℝ} (hγstar : 0 ≤ γstar) (hCγstar : (γstar • 1 - C).PosDef)
    (hopt : worstCaseMultiplierEq r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar)
    {π : Measure (EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x)}
    (hπ : TauCeti.IsCoupling π (worstCasePushforward P₀ C γstar) P₀) :
    r ^ 2 ≤ ∫ z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x, ‖z.1 - z.2‖ ^ 2 ∂π := by
  have : IsProbabilityMeasure (worstCasePushforward P₀ C γstar) :=
    isProbabilityMeasure_worstCasePushforward C γstar
  have hPstar : TauCeti.HasFiniteMoment 2 (worstCasePushforward P₀ C γstar) :=
    hasFiniteMoment_worstCasePushforward hP₀ C γstar
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hfst : TauCeti.HasFiniteMoment 2 π.fst := hπ.fst_eq ▸ hPstar
  have hsnd : TauCeti.HasFiniteMoment 2 π.snd := hπ.snd_eq ▸ hP₀
  have hX : MemLp (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ z.1) 2 π :=
    TauCeti.memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable hfst
  have hY : MemLp (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ z.2) 2 π :=
    TauCeti.memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable hsnd
  set A : Matrix ι_x ι_x ℝ := worstCaseLinearMatrix C γstar
  set M₀ : Matrix ι_x ι_x ℝ := ProbabilityTheory.secondMomentMatrix P₀ id
  set K : Matrix ι_x ι_x ℝ := ProbabilityTheory.crossSecondMomentMatrix π Prod.fst Prod.snd
  have hA_symm : A.IsSymm := isSymm_worstCaseLinearMatrix hCγstar
  have hSX : ProbabilityTheory.secondMomentMatrix π Prod.fst = A * M₀ * A := by
    have hmap : ProbabilityTheory.secondMomentMatrix π Prod.fst =
        ProbabilityTheory.secondMomentMatrix (π.fst) id := by
      ext i j; simp only [ProbabilityTheory.secondMomentMatrix_apply]
      exact (integral_map measurable_fst.aemeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable).symm
    rw [hmap, hπ.fst_eq, secondMomentMatrix_worstCasePushforward hP₀ hCγstar]
  have hSY : ProbabilityTheory.secondMomentMatrix π Prod.snd = M₀ := by
    have hmap : ProbabilityTheory.secondMomentMatrix π Prod.snd =
        ProbabilityTheory.secondMomentMatrix (π.snd) id := by
      ext i j; simp only [ProbabilityTheory.secondMomentMatrix_apply]
      exact (integral_map measurable_snd.aemeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable).symm
    rw [hmap, hπ.snd_eq]
  have hint_eq : ∫ z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x, ‖z.1 - z.2‖ ^ 2 ∂π =
      (A * M₀ * A).trace + M₀.trace - 2 * K.trace := by
    have h1 := ProbabilityTheory.integral_norm_mulVec_sub_sq hX hY
      (1 : Matrix ι_x ι_x ℝ) (1 : Matrix ι_x ι_x ℝ)
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one,
      Matrix.one_mul] at h1
    change ∫ z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x, ‖z.1 - z.2‖ ^ 2 ∂π =
      (ProbabilityTheory.secondMomentMatrix π Prod.fst).trace +
        (ProbabilityTheory.secondMomentMatrix π Prod.snd).trace -
        2 * (ProbabilityTheory.crossSecondMomentMatrix π Prod.snd Prod.fst).trace at h1
    rw [h1, hSX, hSY, ← ProbabilityTheory.crossSecondMomentMatrix_transpose, Matrix.trace_transpose]
  have hr2_eq : r ^ 2 = (A * M₀ * A).trace + M₀.trace - 2 * (A * M₀).trace := by
    have hopt' : ((A - 1) ^ 2 * M₀).trace = r ^ 2 := hopt
    have hsq : (A - 1) ^ 2 * M₀ = A ^ 2 * M₀ - (2 : ℝ) • (A * M₀) + M₀ := by
      have h1 : (A - 1) ^ 2 = A ^ 2 - (2 : ℝ) • A + 1 := by
        ext i j
        rw [sq, sq A]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [← hopt', hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      sq, Matrix.mul_assoc A A M₀, Matrix.trace_mul_comm A (A * M₀)]
    ring
  suffices hK_le : K.trace ≤ (A * M₀).trace by linarith
  rcases eq_or_lt_of_le hγstar with rfl | hγ_pos
  · have hA0 : A = 0 := by simp [A, worstCaseLinearMatrix_def]
    have hSX0 : ProbabilityTheory.secondMomentMatrix π Prod.fst = 0 := by rw [hSX, hA0]; simp
    have hK0 : K = 0 := by
      ext i j
      have hcs := ProbabilityTheory.abs_dotProduct_crossSecondMomentMatrix_mulVec_le
        hX hY (Pi.single i 1) (Pi.single j 1)
      change |Pi.single i 1 ⬝ᵥ (K *ᵥ Pi.single j 1)| ≤ _ at hcs
      rw [single_dotProduct_mulVec_single, single_dotProduct_mulVec_single, hSX0] at hcs
      simp only [Matrix.zero_apply, zero_mul, Real.sqrt_zero, abs_nonpos_iff] at hcs
      exact hcs
    rw [hK0, hA0, Matrix.zero_mul, Matrix.trace_zero]
  · by_cases hne_idx : IsEmpty ι_x
    · simp [Matrix.trace]
    · rw [not_isEmpty_iff] at hne_idx
      have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
      have hγ_eig : ∀ k : ι_x, γstar - hC_herm.eigenvalues k ≠ 0 := by
        intro k
        have hlt := (posDef_smul_one_sub_iff hC γstar).mp hCγstar
        exact (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hlt k).ne'
      rw [trace_eq_sum_dotProduct_eigenvectorBasis hC_herm K,
        trace_eq_sum_dotProduct_eigenvectorBasis hC_herm (A * M₀)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set v : ι_x → ℝ := (hC_herm.eigenvectorBasis k).ofLp
      set α : ℝ := γstar / (γstar - hC_herm.eigenvalues k)
      have hα_pos : 0 < α := by
        have hlt := (posDef_smul_one_sub_iff hC γstar).mp hCγstar
        exact div_pos hγ_pos (sub_eigenvalue_pos_of_gt_maxEigenvalue hC_herm hlt k)
      have hAv : A *ᵥ v = α • v :=
        worstCaseLinearMatrix_mulVec_eigenvectorBasis hC_herm hCγstar.isUnit hγ_eig k
      have hpsd :=
        (ProbabilityTheory.posSemidef_fromBlocks_secondMoment hX hY).dotProduct_mulVec_nonneg
          (Sum.elim (-v) (α • v))
      have hblocks : star (Sum.elim (-v) (α • v)) ⬝ᵥ
          Matrix.fromBlocks (ProbabilityTheory.secondMomentMatrix π Prod.fst) K
            (ProbabilityTheory.crossSecondMomentMatrix π Prod.snd Prod.fst)
            (ProbabilityTheory.secondMomentMatrix π Prod.snd) *ᵥ Sum.elim (-v) (α • v) =
          2 * α * (α * (v ⬝ᵥ (M₀ *ᵥ v)) - v ⬝ᵥ (K *ᵥ v)) := by
        have hK_sym : ProbabilityTheory.crossSecondMomentMatrix π Prod.snd Prod.fst = Kᵀ :=
          (ProbabilityTheory.crossSecondMomentMatrix_transpose π Prod.fst Prod.snd).symm
        rw [hSX, hSY, hK_sym]
        simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec,
          Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have hsub_inl : ((-v ⊕ᵥ α • v) ∘ Sum.inl) = -v := funext fun _ ↦ rfl
        have hsub_inr : ((-v ⊕ᵥ α • v) ∘ Sum.inr) = α • v := funext fun _ ↦ rfl
        rw [hsub_inl, hsub_inr]
        have hb1 : (-v) ⬝ᵥ ((A * M₀ * A) *ᵥ (-v)) = α ^ 2 * (v ⬝ᵥ (M₀ *ᵥ v)) := by
          rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
            ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
            ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hA_symm.eq, hAv, smul_dotProduct, smul_eq_mul]
          ring
        have hb2 : (-v) ⬝ᵥ (K *ᵥ (α • v)) = -(α * (v ⬝ᵥ (K *ᵥ v))) := by
          rw [Matrix.mulVec_smul, dotProduct_smul, neg_dotProduct, smul_eq_mul]
          ring
        have hb3 : (α • v) ⬝ᵥ (Kᵀ *ᵥ (-v)) = -(α * (v ⬝ᵥ (K *ᵥ v))) := by
          rw [Matrix.mulVec_neg, dotProduct_neg, smul_dotProduct, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_comm, smul_eq_mul]
        have hb4 : (α • v) ⬝ᵥ (M₀ *ᵥ (α • v)) = α ^ 2 * (v ⬝ᵥ (M₀ *ᵥ v)) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        have hrew : (∑ x, -(v x) * (((A * M₀ * A) *ᵥ (-v)) x)) +
            (∑ x, -(v x) * (K *ᵥ (α • v)) x) +
            ((∑ x, α * v x * (Kᵀ *ᵥ (-v)) x) + (∑ x, α * v x * (M₀ *ᵥ (α • v)) x)) =
            (-v) ⬝ᵥ ((A * M₀ * A) *ᵥ (-v)) + (-v) ⬝ᵥ (K *ᵥ (α • v)) +
              (α • v) ⬝ᵥ (Kᵀ *ᵥ (-v)) + (α • v) ⬝ᵥ (M₀ *ᵥ (α • v)) := by
          simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hrew, hb1, hb2, hb3, hb4]
        simp only [dotProduct]
        ring
      rw [hblocks] at hpsd
      have hrhs : v ⬝ᵥ ((A * M₀) *ᵥ v) = α * (v ⬝ᵥ (M₀ *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hA_symm.eq, hAv, smul_dotProduct, smul_eq_mul]
      rw [hrhs]
      have hpos2α : 0 < 2 * α := mul_pos two_pos hα_pos
      nlinarith

/-- Extremality on the Wasserstein ball boundary (`Reformulation.tex:178-181`):
`W_2(P^\star, P₀) = r` whenever `0 ≤ r`, `0 ≤ γ^\star`, `γ^\star I - C ≻ 0`, and
`worstCaseMultiplierEq r M₀ C γ^\star` holds. -/
theorem wassersteinEDist_worstCasePushforward_eq
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) {C : Matrix ι_x ι_x ℝ} (hC : C.IsSymm)
    {γstar r : ℝ} (hr : 0 ≤ r) (hγstar : 0 ≤ γstar) (hCγstar : (γstar • 1 - C).PosDef)
    (hopt : worstCaseMultiplierEq r (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar) :
    TauCeti.wassersteinEDist 2 (worstCasePushforward P₀ C γstar) P₀ = ENNReal.ofReal r := by
  refine le_antisymm (wassersteinEDist_worstCasePushforward_le hP₀ hr hCγstar hopt.le) ?_
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    have : IsProbabilityMeasure (worstCasePushforward P₀ C γstar) :=
      isProbabilityMeasure_worstCasePushforward C γstar
    have hPstar : TauCeti.HasFiniteMoment 2 (worstCasePushforward P₀ C γstar) :=
      hasFiniteMoment_worstCasePushforward hP₀ C γstar
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hint : Integrable
        (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ ‖z.1 - z.2‖ ^ 2) π :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ.fst_eq ▸ hPstar) (hπ.snd_eq ▸ hP₀)
    have hsq : ENNReal.ofReal r ^ 2 ≤
        eLpNorm (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦ edist z.1 z.2) 2 π ^ 2 := by
      have hcongr : (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) = fun z ↦ ‖edist z.1 z.2‖ₑ ^ 2 :=
        funext fun z ↦ by
          rw [eNorm_eq_self, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      have hlp : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π =
          eLpNorm (fun z : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_x ↦
            edist z.1 z.2) 2 π ^ 2 := by
        rw [hcongr]
        simpa using TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (by decide : (2 : ℕ) ≠ 0)
          (continuous_fst.edist continuous_snd).aestronglyMeasurable
      rw [← hlp, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_pow hr]
      exact ENNReal.ofReal_le_ofReal
        (integral_norm_sub_sq_ge_of_isCoupling_worstCasePushforward
          hP₀ hC hγstar hCγstar hopt hπ)
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
      (by simpa [ENNReal.rpow_two] using hsq)

end BoundaryExtremality

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity witness** for Theorem 3 (`worst_dist`) and boundary
extremality (`wassersteinEDist_worstCasePushforward_eq`): on the scalar single-stage system
(`T = 1, n = 1, m = 1`, `Q = exampleQ`, `R = exampleR 1`, `K = 0`, `r = 1`) with standard
Gaussian nominal distribution `P₀ = stdGaussian (EuclideanSpace ℝ (StateTrajIdx 1 1))`, all
standing hypotheses hold jointly, a unique optimal multiplier `γ^\star > λ_max(C)` exists, and
for every such `γ^\star` the pushforward `P^\star = worstCasePushforward P₀ C γ^\star` lies in the
type-2 Wasserstein ball of radius `1`, achieves the primal-dual value `g(γ^\star)`, maximizes
`𝔼_P[wᵀ C w]` over the ball, and satisfies `W_2(P^\star, P₀) = 1`. -/
theorem worst_dist_intended_domain_witness :
    let P₀ : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1)) :=
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (StateTrajIdx 1 1))
    IsProbabilityMeasure P₀ ∧
      TauCeti.HasFiniteMoment 2 P₀ ∧
      P₀ ≪ volume ∧
      (ProbabilityTheory.secondMomentMatrix P₀ id).PosDef ∧
      ∃ C : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ, ∃ hC : C.IsSymm,
        0 < (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue ∧
        (∃! γstar : ℝ, (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γstar ∧
          worstCaseMultiplierEq 1 (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar) ∧
        ∀ γstar : ℝ, (Matrix.isHermitian_iff_isSymm.mpr hC).maxEigenvalue < γstar →
          worstCaseMultiplierEq 1 (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar →
          (worstCasePushforward P₀ C γstar ∈ Optimization.wassersteinMomentBall 2 P₀ 1 ∧
            ∫ w : EuclideanSpace ℝ (StateTrajIdx 1 1), w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)
                ∂(worstCasePushforward P₀ C γstar) =
              quadDualObjective 1 (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar ∧
            IsGreatest
              ((fun P ↦ ∫ w : EuclideanSpace ℝ (StateTrajIdx 1 1), w.ofLp ⬝ᵥ (C *ᵥ w.ofLp) ∂P) ''
                Optimization.wassersteinMomentBall 2 P₀ 1)
              (∫ w : EuclideanSpace ℝ (StateTrajIdx 1 1), w.ofLp ⬝ᵥ (C *ᵥ w.ofLp)
                ∂(worstCasePushforward P₀ C γstar))) ∧
          TauCeti.wassersteinEDist 2 (worstCasePushforward P₀ C γstar) P₀ = ENNReal.ofReal 1 := by
  let P₀ : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (StateTrajIdx 1 1))
  let C : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
    regretMatrix exampleF exampleG exampleQ (exampleR 1) 0
  have hprob : IsProbabilityMeasure P₀ := inferInstance
  have hP₀ : TauCeti.HasFiniteMoment 2 P₀ := by
    refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
    have hid : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
    exact (memLp_congr_eNorm hid.aestronglyMeasurable
      (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
      (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).mp hid
  have hAC : P₀ ≪ volume := by
    dsimp [P₀]
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hM₀ : (ProbabilityTheory.secondMomentMatrix P₀ id).PosDef :=
    posDef_secondMomentMatrix_of_absolutelyContinuous hP₀ hAC
  have hC : C.IsSymm := isSymm_regretMatrix posSemidef_exampleQ (posDef_exampleR one_pos) 0
  have hC_herm : C.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hC
  have hC_max_pos : 0 < hC_herm.maxEigenvalue := by
    let w₀ : StateTrajIdx 1 1 → ℝ := packDisturbanceTraj (fun _ ↦ 1) (fun _ _ ↦ 0)
    have hcost0 : quadControlCost exampleF exampleG exampleQ (exampleR 1) 0 w₀ = 1 := by
      have h0 : (0 : InputTrajIdx 1 1 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
      rw [h0, example_quadControlCost]
      norm_num
    have hcost_half :
        quadControlCost exampleF exampleG exampleQ (exampleR 1) (fun _ ↦ (-1 / 2 : ℝ)) w₀ =
          1 / 2 := by
      rw [example_quadControlCost]
      norm_num
    have hopt_le :
        quadControlCost exampleF exampleG exampleQ (exampleR 1)
            (optimalNoncausalControl exampleF exampleG exampleQ (exampleR 1) w₀) w₀ ≤
          1 / 2 := by
      have hleast :=
        (isLeast_quadControlCost_optimalNoncausalControl (F := exampleF) (G := exampleG)
          posSemidef_exampleQ (posDef_exampleR one_pos) w₀).2 ⟨fun _ ↦ (-1 / 2 : ℝ), rfl⟩
      linarith
    have hquad_pos : 0 < w₀ ⬝ᵥ (C *ᵥ w₀) := by
      rw [← controllerRegret_eq_dotProduct_regretMatrix
        posSemidef_exampleQ (posDef_exampleR one_pos) 0 w₀, controllerRegret_def,
        Matrix.zero_mulVec]
      linarith
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct] at hquad_pos
      exact lt_irrefl 0 hquad_pos
    have hww_pos : 0 < w₀ ⬝ᵥ w₀ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw₀_ne
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w₀ j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    by_contra hle
    push Not at hle
    let γ₀ : ℝ := (w₀ ⬝ᵥ (C *ᵥ w₀)) / (2 * (w₀ ⬝ᵥ w₀))
    have hγ₀_pos : 0 < γ₀ := div_pos hquad_pos (by positivity)
    have hpd : (γ₀ • 1 - C).PosDef :=
      (posDef_smul_one_sub_iff hC γ₀).mpr (lt_of_le_of_lt hle hγ₀_pos)
    have hpd_pos : 0 < star w₀ ⬝ᵥ ((γ₀ • 1 - C) *ᵥ w₀) := hpd.dotProduct_mulVec_pos hw₀_ne
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hpd_pos
    have hcancel : γ₀ * (w₀ ⬝ᵥ w₀) = (w₀ ⬝ᵥ (C *ᵥ w₀)) / 2 := by
      dsimp only [γ₀]
      field_simp [hww_pos.ne']
    linarith
  have huniq :
      ∃! γstar : ℝ, hC_herm.maxEigenvalue < γstar ∧
        worstCaseMultiplierEq 1 (ProbabilityTheory.secondMomentMatrix P₀ id) C γstar :=
    existsUnique_worstCaseMultiplierEq_of_maxEigenvalue_pos one_pos hM₀ hC hC_max_pos
  refine ⟨hprob, hP₀, hAC, hM₀, C, hC, hC_max_pos, huniq, fun γstar hγstar_gt hopt ↦ ?_⟩
  have hγstar_nonneg : 0 ≤ γstar := (hC_max_pos.trans hγstar_gt).le
  have hCγstar : (γstar • 1 - C).PosDef := (posDef_smul_one_sub_iff hC γstar).mpr hγstar_gt
  exact ⟨worst_dist hP₀ hAC one_pos hC hC_max_pos.ne' hγstar_nonneg hCγstar hopt,
    wassersteinEDist_worstCasePushforward_eq hP₀ hC zero_le_one hγstar_nonneg hCγstar hopt⟩

end IntendedDomainWitness

end Papers.arxiv_2304_06783
