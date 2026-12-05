module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Homomorphically encrypted gradient descent algorithms for quadratic
   programming", arXiv:2309.01559, https://arxiv.org/abs/2309.01559. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2309_01559.Defs

import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Unconstrained Quadratic Programming, Smoothness, Strong Convexity, and Descent Rates

Formalizes Section II of Bertolace, Gatsis, and Margellos (`arXiv:2309.01559`,
`main.tex:131-182`), including:

- Smoothness (`ContDiff ℝ ⊤`), gradient (`∇ f(x) = Q x + p`), convexity for `Q ≽ 0`, and unique
  closed-form minimizer `x* = -Q⁻¹ p` for `Q ≻ 0`.
- Spectral operator norm identities for real symmetric matrices `A` and `I - η Q`
  (`isSymm_one_sub_smul`), reusing `Matrix.IsSymm.minEigenvalue`,
  `Matrix.IsSymm.maxEigenvalue`, and `Matrix.PosDef.spectralCond` from
  `PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`.
- Second-order Hessian strong-convexity criterion (`main.tex:169`) and exact `λ_max`-smoothness /
  `λ_min`-strong convexity of unconstrained QPs.
- Convergence rates for Gradient Descent (general and quadratic optimal step `2 / (λ_min + λ_max)`)
  and Nesterov's Accelerated Gradient Descent (via Lyapunov estimate-sequence decay), together with
  Table 1 (`tbl:algoComparison`, `main.tex:171-182`) iteration-complexity bounds.
-/

public section

namespace Papers.arxiv_2309_01559

open scoped InnerProductSpace RealInnerProductSpace
open Matrix Filter Topology

/-! ### QP Differentiability, Gradient, Convexity, and Minimizers -/

section QPProperties

variable {ι : Type*} [Fintype ι]

/-- Continuous linear map induced by `x ↦ Q *ᵥ x` on `EuclideanSpace ℝ ι`. -/
noncomputable def toEuclideanCLM (Q : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Q *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [mulVec_smul] }

theorem toEuclideanCLM_apply (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    toEuclideanCLM Q x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := by
  rfl

/-- Unconstrained QP objectives are `C^∞` smooth on `EuclideanSpace ℝ ι`. -/
theorem contDiff_qpObj (Q : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (qpObj Q p) := by
  have heq : qpObj Q p = fun x ↦ (1 / 2 : ℝ) * ⟪x, toEuclideanCLM Q x⟫ + ⟪p, x⟫ := by
    ext x
    rw [qpObj_eq, toEuclideanCLM_apply]
  rw [heq]
  exact (contDiff_const.mul (contDiff_id.inner ℝ (toEuclideanCLM Q).contDiff)).add
    (contDiff_const.inner ℝ contDiff_id)

/-- For symmetric `Q`, the gradient of `qpObj Q p` at `x` is `Q x + p` (`main.tex:150`). -/
theorem hasGradientAt_qpObj {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (p x : EuclideanSpace ℝ ι) :
    HasGradientAt (qpObj Q p) (qpGrad Q p x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : qpObj Q p = fun y ↦ (1 / 2 : ℝ) * ⟪y, toEuclideanCLM Q y⟫ + ⟪p, y⟫ := by
    ext y
    rw [qpObj_eq, toEuclideanCLM_apply]
  rw [heq]
  have hquad := (hasFDerivAt_id x).inner ℝ (toEuclideanCLM Q).hasFDerivAt
  have hlin := (hasFDerivAt_const p x).inner ℝ (hasFDerivAt_id x)
  have hsum : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, toEuclideanCLM Q y⟫ + ⟪p, y⟫)
      ((1 / 2 : ℝ) •
          ((fderivInnerCLM ℝ (x, toEuclideanCLM Q x)).comp
            ((ContinuousLinearMap.id ℝ _).prod (toEuclideanCLM Q))) +
        (fderivInnerCLM ℝ (p, x)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)))
      x :=
    (hquad.const_mul (1 / 2 : ℝ)).add hlin
  have hderiv_eq : (1 / 2 : ℝ) •
        ((fderivInnerCLM ℝ (x, toEuclideanCLM Q x)).comp
          ((ContinuousLinearMap.id ℝ _).prod (toEuclideanCLM Q))) +
      (fderivInnerCLM ℝ (p, x)).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (qpGrad Q p x) := by
    ext v
    have hsym : ⟪x, toEuclideanCLM Q v⟫ = ⟪toEuclideanCLM Q x, v⟫ := by
      simp only [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
      fderivInnerCLM_apply, inner_zero_left, add_zero, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, qpGrad_eq, ← toEuclideanCLM_apply, inner_add_left,
      real_inner_comm (toEuclideanCLM Q x) v, hsym]
    ring
  rw [hderiv_eq] at hsum
  exact hsum

/-- Explicit gradient formula `∇ (qpObj Q p) x = qpGrad Q p x` for symmetric `Q`
(`main.tex:150`). -/
theorem gradient_qpObj {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (p x : EuclideanSpace ℝ ι) :
    gradient (qpObj Q p) x = qpGrad Q p x :=
  (hasGradientAt_qpObj hQ p x).gradient

/-- Convexity of the unconstrained QP when `Q ≽ 0` (`main.tex:138`). -/
theorem convexOn_qpObj_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (p : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (qpObj Q p) := by
  refine convexOn_of_forall_add_inner_le convex_univ (g := qpGrad Q p) ?_
  intro x _ y _
  have ht := qpObj_taylor hQ.isHermitian.isSymm p x y
  have hnonneg : 0 ≤ (y - x).ofLp ⬝ᵥ (Q *ᵥ (y - x).ofLp) := by
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (y - x).ofLp
  linarith

/-- First-order optimality characterization for a convex QP (`Q ≽ 0`): `x*` is a global minimizer
iff `Q x* + p = 0` (`main.tex:260`). -/
theorem isMinOn_qpObj_iff_qpGrad_eq_zero {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (p xStar : EuclideanSpace ℝ ι) :
    IsMinOn (qpObj Q p) Set.univ xStar ↔ qpGrad Q p xStar = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (qpObj Q p) xStar := hmin.isLocalMin Filter.univ_mem
    have hgrad := hloc.hasFDerivAt_eq_zero
      (hasGradientAt_qpObj hQ.isHermitian.isSymm p xStar).hasFDerivAt
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective (by simpa using hgrad)
  · intro hgrad y _
    have ht := qpObj_taylor hQ.isHermitian.isSymm p xStar y
    have hnonneg : 0 ≤ (y - xStar).ofLp ⬝ᵥ (Q *ᵥ (y - xStar).ofLp) := by
      simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (y - xStar).ofLp
    rw [hgrad, inner_zero_left] at ht
    change qpObj Q p xStar ≤ qpObj Q p y
    linarith

/-- Explicit closed-form formula `x* = -Q⁻¹ p` for the unique minimizer when `Q ≻ 0`
(`main.tex:140`). -/
theorem isMinOn_qpObj_neg_inv_mulVec [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (p : EuclideanSpace ℝ ι) :
    IsMinOn (qpObj Q p) Set.univ (-(WithLp.toLp 2 (Q⁻¹ *ᵥ p.ofLp))) := by
  rw [isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef]
  ext i
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hmul : Q *ᵥ (-(Q⁻¹ *ᵥ p.ofLp)) = -p.ofLp := by
    rw [mulVec_neg, mulVec_mulVec, hinv, one_mulVec]
  rw [qpGrad_eq]
  simp only [WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply, WithLp.ofLp_zero,
    Pi.zero_apply, hmul]
  ring

/-- Closed-form unique unconstrained minimizer `x* = -Q⁻¹ p` for a strictly positive-definite QP
(`Q ≻ 0`, `main.tex:140`). -/
theorem existsUnique_isMinOn_qpObj_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (p : EuclideanSpace ℝ ι) :
    ∃! xStar : EuclideanSpace ℝ ι, IsMinOn (qpObj Q p) Set.univ xStar := by
  classical
  refine ⟨-(WithLp.toLp 2 (Q⁻¹ *ᵥ p.ofLp)), isMinOn_qpObj_neg_inv_mulVec hQ p, ?_⟩
  intro y hy
  rw [isMinOn_qpObj_iff_qpGrad_eq_zero hQ.posSemidef] at hy
  have hmul : Q *ᵥ y.ofLp = -p.ofLp := by
    ext i
    have hi : (qpGrad Q p y).ofLp i = 0 := by rw [hy]; rfl
    rw [qpGrad_eq] at hi
    simp only [WithLp.ofLp_add, Pi.add_apply] at hi
    simp only [Pi.neg_apply]
    linarith
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hinv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hy_eq : y.ofLp = -(Q⁻¹ *ᵥ p.ofLp) := by
    calc y.ofLp = (1 : Matrix ι ι ℝ) *ᵥ y.ofLp := (one_mulVec _).symm
      _ = (Q⁻¹ * Q) *ᵥ y.ofLp := by rw [hinv]
      _ = Q⁻¹ *ᵥ (Q *ᵥ y.ofLp) := (mulVec_mulVec _ _ _).symm
      _ = Q⁻¹ *ᵥ (-p.ofLp) := by rw [hmul]
      _ = -(Q⁻¹ *ᵥ p.ofLp) := mulVec_neg _ _
  ext i
  simpa only [WithLp.ofLp_neg, Pi.neg_apply] using congrFun hy_eq i

end QPProperties

/-! ### Spectral Operator Norms of Real Symmetric Matrices -/

section SpectralNorm

variable {ι : Type*} [Fintype ι]

private lemma norm_sq_toEuclideanCLM_eq_sum [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    let hH := isHermitian_iff_isSymm.mpr hA
    let b := hH.eigenvectorBasis
    ‖toEuclideanCLM A x‖ ^ 2 = ∑ i, (hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 ∧
      ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
  intro hH b
  have hnorm_x : ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
    calc ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (b.repr x i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr x)
  have hrepr : ∀ i, b.repr (toEuclideanCLM A x) i = hH.eigenvalues i * b.repr x i := by
    intro i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq,
      hH.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  refine ⟨?_, hnorm_x⟩
  calc ‖toEuclideanCLM A x‖ ^ 2 = ‖b.repr (toEuclideanCLM A x)‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map]
    _ = ∑ i, (b.repr (toEuclideanCLM A x) i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ = ∑ i, (hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrepr i, mul_pow]

/-- If every eigenvalue of a real symmetric matrix `A` has absolute value at most `M ≥ 0`, then
`‖A x‖ ≤ M * ‖x‖` in the Euclidean norm. -/
theorem norm_toEuclideanCLM_le_of_abs_eigenvalues_le {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {M : ℝ} (hM : 0 ≤ M)
    (heig : ∀ i, |(by classical exact (isHermitian_iff_isSymm.mpr hA).eigenvalues i)| ≤ M)
    (x : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM A x‖ ≤ M * ‖x‖ := by
  classical
  have ⟨hAx, hx⟩ := norm_sq_toEuclideanCLM_eq_sum hA x
  have hsq : ‖toEuclideanCLM A x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [hAx, mul_pow, hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi : |(isHermitian_iff_isSymm.mpr hA).eigenvalues i| ≤ M := by
      simpa using heig i
    have hsq_le : ((isHermitian_iff_isSymm.mpr hA).eigenvalues i) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    exact hsq_le
  nlinarith [norm_nonneg (toEuclideanCLM A x), mul_nonneg hM (norm_nonneg x)]

/-- Operator norm bound for a real symmetric matrix `A`:
`‖toEuclideanCLM A‖ ≤ max |λ_min(A)| |λ_max(A)|`. -/
theorem opNorm_toEuclideanCLM_isSymm_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ‖toEuclideanCLM A‖ ≤ max |hA.minEigenvalue| |hA.maxEigenvalue| := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _
    (le_trans (abs_nonneg _) (le_max_left _ _)) fun x ↦ ?_
  refine norm_toEuclideanCLM_le_of_abs_eigenvalues_le hA
    (le_trans (abs_nonneg _) (le_max_left _ _)) (fun i ↦ ?_) x
  have hlo : hA.minEigenvalue ≤ (isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
    rw [Matrix.IsSymm.minEigenvalue_def]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hhi : (isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ hA.maxEigenvalue := by
    rw [Matrix.IsSymm.maxEigenvalue_def]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  rw [abs_le]
  constructor
  · have h1 : -max |hA.minEigenvalue| |hA.maxEigenvalue| ≤ -|hA.minEigenvalue| :=
      neg_le_neg (le_max_left _ _)
    have h2 : -|hA.minEigenvalue| ≤ hA.minEigenvalue := neg_abs_le _
    linarith
  · have h1 : hA.maxEigenvalue ≤ |hA.maxEigenvalue| := le_abs_self _
    have h2 : |hA.maxEigenvalue| ≤ max |hA.minEigenvalue| |hA.maxEigenvalue| := le_max_right _ _
    linarith

/-- Exact Euclidean spectral operator norm of a real symmetric matrix `A`:
`‖toEuclideanCLM A‖ = max |λ_min(A)| |λ_max(A)|`. -/
theorem opNorm_toEuclideanCLM_isSymm_eq [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ‖toEuclideanCLM A‖ = max |hA.minEigenvalue| |hA.maxEigenvalue| := by
  refine le_antisymm (opNorm_toEuclideanCLM_isSymm_le hA) (max_le ?_ ?_)
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [dotProduct, sq, x] using hv1
      nlinarith [norm_nonneg x]
    have hAx : toEuclideanCLM A x = hA.minEigenvalue • x := by
      ext i
      simpa [toEuclideanCLM_apply, x] using congrFun heig i
    have hle := (toEuclideanCLM A).le_opNorm x
    rw [hAx, norm_smul, Real.norm_eq_abs, hx_norm, mul_one, mul_one] at hle
    exact hle
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [dotProduct, sq, x] using hv1
      nlinarith [norm_nonneg x]
    have hAx : toEuclideanCLM A x = hA.maxEigenvalue • x := by
      ext i
      simpa [toEuclideanCLM_apply, x] using congrFun heig i
    have hle := (toEuclideanCLM A).le_opNorm x
    rw [hAx, norm_smul, Real.norm_eq_abs, hx_norm, mul_one, mul_one] at hle
    exact hle

omit [Fintype ι] in
/-- Symmetry of the gradient-descent iteration matrix `I - η Q` for symmetric `Q`. -/
theorem isSymm_one_sub_smul [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (η : ℝ) :
    (1 - η • Q).IsSymm := by
  rw [Matrix.IsSymm, transpose_sub, transpose_one, transpose_smul, hQ.eq]

/-- Exact operator norm of the GD iteration matrix `I - η Q` for symmetric `Q` and `η ≥ 0`:
`‖I - η Q‖ = max |1 - η λ_min(Q)| |1 - η λ_max(Q)|`. -/
theorem opNorm_one_sub_smul_eq [DecidableEq ι] [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {η : ℝ} (hη : 0 ≤ η) :
    ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ =
      max |1 - η * hQ.minEigenvalue| |1 - η * hQ.maxEigenvalue| := by
  have hS : (1 - η • Q).IsSymm := isSymm_one_sub_smul hQ η
  rw [opNorm_toEuclideanCLM_isSymm_eq hS]
  have hmin_eq : hS.minEigenvalue = 1 - η * hQ.maxEigenvalue := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv1, heig⟩ := hQ.exists_unit_eigenvector_maxEigenvalue
      have h := hS.minEigenvalue_mul_dotProduct_le v
      have hmul : (1 - η • Q) *ᵥ v = (1 - η * hQ.maxEigenvalue) • v := by
        rw [sub_mulVec, one_mulVec, smul_mulVec, heig, smul_smul, sub_smul, one_smul]
      rw [hmul, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h
      exact h
    · refine hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have hhi := hQ.dotProduct_mulVec_le_maxEigenvalue_mul c
      rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      nlinarith
  have hmax_eq : hS.maxEigenvalue = 1 - η * hQ.minEigenvalue := by
    refine le_antisymm ?_ ?_
    · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hlo := hQ.minEigenvalue_mul_dotProduct_le c
      rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      nlinarith
    · obtain ⟨v, hv1, heig⟩ := hQ.exists_unit_eigenvector_minEigenvalue
      have h := hS.dotProduct_mulVec_le_maxEigenvalue_mul v
      have hmul : (1 - η • Q) *ᵥ v = (1 - η * hQ.minEigenvalue) • v := by
        rw [sub_mulVec, one_mulVec, smul_mulVec, heig, smul_smul, sub_smul, one_smul]
      rw [hmul, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h
      exact h
  rw [hmin_eq, hmax_eq, max_comm]

/-- Contraction criterion for symmetric positive definite `Q`: for `0 < η < 2 / λ_max(Q)`,
`‖I - η Q‖ < 1` (`main.tex:260`). -/
theorem opNorm_one_sub_smul_lt_one [DecidableEq ι] [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {η : ℝ} (hη0 : 0 < η) (hη_hi : η < 2 / hQ.isHermitian.isSymm.maxEigenvalue) :
    ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ < 1 := by
  have hSymm := hQ.isHermitian.isSymm
  have hmin_pos : 0 < hSymm.minEigenvalue := hQ.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hSymm.maxEigenvalue := hQ.maxEigenvalue_pos
  have hle : hSymm.minEigenvalue ≤ hSymm.maxEigenvalue := hSymm.minEigenvalue_le_maxEigenvalue
  have hηmax_pos : 0 < η * hSymm.maxEigenvalue := mul_pos hη0 hmax_pos
  have hηmax : η * hSymm.maxEigenvalue < 2 := (lt_div_iff₀ hmax_pos).mp hη_hi
  have hηmin_pos : 0 < η * hSymm.minEigenvalue := mul_pos hη0 hmin_pos
  have hηmin_lt : η * hSymm.minEigenvalue < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hη0.le) hηmax
  rw [opNorm_one_sub_smul_eq hSymm hη0.le]
  refine max_lt ?_ ?_ <;> rw [abs_lt] <;> constructor <;> linarith

/-- Exact contraction factor for optimal GD step-size `η = 2 / (λ_min + λ_max)` (Algorithm 2,
`main.tex:321`): `‖I - η Q‖ = (κ - 1) / (κ + 1)`. -/
theorem opNorm_one_sub_optimal_step [DecidableEq ι] [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) :
    let hSymm := hQ.isHermitian.isSymm
    let η := 2 / (hSymm.minEigenvalue + hSymm.maxEigenvalue)
    ‖toEuclideanCLM (1 - η • Q : Matrix ι ι ℝ)‖ =
      (hQ.spectralCond - 1) / (hQ.spectralCond + 1) := by
  intro hSymm η
  have hmin_pos : 0 < hSymm.minEigenvalue := hQ.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hSymm.maxEigenvalue := hQ.maxEigenvalue_pos
  have hle : hSymm.minEigenvalue ≤ hSymm.maxEigenvalue := hSymm.minEigenvalue_le_maxEigenvalue
  have hsum_pos : 0 < hSymm.minEigenvalue + hSymm.maxEigenvalue := add_pos hmin_pos hmax_pos
  have hη_nonneg : 0 ≤ η := div_nonneg (by positivity) hsum_pos.le
  rw [opNorm_one_sub_smul_eq hSymm hη_nonneg]
  have h1 : 1 - η * hSymm.minEigenvalue =
      (hSymm.maxEigenvalue - hSymm.minEigenvalue) /
        (hSymm.minEigenvalue + hSymm.maxEigenvalue) := by
    dsimp only [η]
    field_simp [hsum_pos.ne']
    ring
  have h2 : 1 - η * hSymm.maxEigenvalue =
      -((hSymm.maxEigenvalue - hSymm.minEigenvalue) /
        (hSymm.minEigenvalue + hSymm.maxEigenvalue)) := by
    dsimp only [η]
    field_simp [hsum_pos.ne']
    ring
  have hratio_nonneg :
      0 ≤ (hSymm.maxEigenvalue - hSymm.minEigenvalue) /
        (hSymm.minEigenvalue + hSymm.maxEigenvalue) :=
    div_nonneg (sub_nonneg.mpr hle) hsum_pos.le
  rw [h1, h2, abs_neg, max_self, abs_of_nonneg hratio_nonneg, Matrix.PosDef.spectralCond_def]
  field_simp [hmin_pos.ne', hsum_pos.ne']
  ring

end SpectralNorm

/-! ### Section II: Hessian Criterion, QP Smoothness & Strong Convexity -/

section HessianAndQPCurvature

/-- Section II Hessian strong-convexity criterion (`main.tex:169`): if `f` is twice continuously
differentiable and its Hessian satisfies `⟪H(x) v, v⟫ ≥ α ‖v‖²` everywhere (`α > 0`), then `f` is
`α`-strongly convex (Definition 2.2). -/
theorem isAlphaStronglyConvex_of_hessian_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {α : ℝ} (hα : 0 < α)
    (hC2 : ContDiff ℝ 2 f)
    (hHess : ∀ x v : E, α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫) :
    IsAlphaStronglyConvex α f := by
  have hdiff : Differentiable ℝ f := hC2.differentiable (by norm_num)
  have hC1_grad : ContDiff ℝ 1 (gradient f) := by
    have hgrad_eq : gradient f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := by
      ext x
      exact (hdiff x).hasGradientAt.gradient
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hC2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hdiff_grad : Differentiable ℝ (gradient f) := hC1_grad.differentiable one_ne_zero
  rw [isAlphaStronglyConvex_iff]
  refine ⟨hα, hdiff, fun x y ↦ ?_⟩
  let d : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • d
  let g : ℝ → ℝ := fun t ↦ f (γ t) - (α / 2) * t ^ 2 * ‖d‖ ^ 2
  have hγ_deriv : ∀ t, HasDerivAt γ d t := fun t ↦ by
    have h := ((hasDerivAt_id t).smul_const d).const_add x
    simpa only [id_eq, one_smul] using h
  have hg_deriv : ∀ t, HasDerivAt g (⟪gradient f (γ t), d⟫ - α * t * ‖d‖ ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), d⟫ t := by
      have hf' := (hdiff (γ t)).hasGradientAt.hasFDerivAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf'.comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (α / 2) * s ^ 2 * ‖d‖ ^ 2) (α * t * ‖d‖ ^ 2) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (α / 2)).mul_const (‖d‖ ^ 2)
      convert hp using 1
      ring
    exact h1.sub h2
  have hg'_eq : deriv g = fun t ↦ ⟪gradient f (γ t), d⟫ - α * t * ‖d‖ ^ 2 :=
    funext fun t ↦ (hg_deriv t).deriv
  have hg''_deriv : ∀ t,
      HasDerivAt (deriv g) (⟪fderiv ℝ (gradient f) (γ t) d, d⟫ - α * ‖d‖ ^ 2) t := fun t ↦ by
    rw [hg'_eq]
    have h1 : HasDerivAt (fun s ↦ ⟪gradient f (γ s), d⟫)
        ⟪fderiv ℝ (gradient f) (γ t) d, d⟫ t := by
      have hgd : HasDerivAt (fun s ↦ gradient f (γ s)) (fderiv ℝ (gradient f) (γ t) d) t :=
        (hdiff_grad (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hin := (InnerProductSpace.toDual ℝ E d).hasFDerivAt.comp_hasDerivAt t hgd
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
        real_inner_comm d] using hin
    have h2 : HasDerivAt (fun s : ℝ ↦ α * s * ‖d‖ ^ 2) (α * ‖d‖ ^ 2) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ α * s * ‖d‖ ^ 2) (α * 1 * ‖d‖ ^ 2) t :=
        ((hasDerivAt_id' t).const_mul α).mul_const (‖d‖ ^ 2)
      simpa only [mul_one] using hl
    exact h1.sub h2
  have hconv : ConvexOn ℝ Set.univ g := by
    refine convexOn_of_deriv2_nonneg' convex_univ
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ (hg''_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    change 0 ≤ deriv (deriv g) t
    rw [(hg''_deriv t).deriv]
    linarith [hHess (γ t) d]
  have hsub := hconv.add_le_of_hasFDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (hg_deriv 0).hasFDerivAt
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, d]
  have hneg : ⟪gradient f x, d⟫ = -⟪gradient f x, x - y⟫ := by
    dsimp only [d]
    rw [← inner_neg_right, neg_sub]
  have hnorm : ‖d‖ = ‖x - y‖ := norm_sub_rev y x
  simp only [g, hγ0, hγ1, ContinuousLinearMap.toSpanSingleton_apply, sub_zero,
    zero_pow two_ne_zero, mul_zero, zero_mul, one_pow, mul_one, smul_eq_mul, one_mul] at hsub
  rw [hneg, hnorm] at hsub
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Section II (`main.tex:169`): a convex QP `f(x) = (1/2) xᵀ Q x + pᵀ x` with `Q ≽ 0` is
`λ_max(Q)`-smooth (Definition 2.1). -/
theorem qpObj_isBetaSmooth {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (p : EuclideanSpace ℝ ι) :
    IsBetaSmooth hQ.isHermitian.isSymm.maxEigenvalue (qpObj Q p) := by
  have hSymm := hQ.isHermitian.isSymm
  have hmin_nonneg : 0 ≤ hSymm.minEigenvalue := by
    refine hSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg c
  have hmax_nonneg : 0 ≤ hSymm.maxEigenvalue :=
    le_trans hmin_nonneg hSymm.minEigenvalue_le_maxEigenvalue
  rw [isBetaSmooth_iff]
  refine ⟨(contDiff_qpObj Q p).of_le le_top, fun x y ↦ ?_⟩
  rw [gradient_qpObj hSymm, gradient_qpObj hSymm, qpGrad_sub, ← toEuclideanCLM_apply]
  have hnorm : ‖toEuclideanCLM Q‖ = hSymm.maxEigenvalue := by
    rw [opNorm_toEuclideanCLM_isSymm_eq hSymm, abs_of_nonneg hmin_nonneg,
      abs_of_nonneg hmax_nonneg, max_eq_right hSymm.minEigenvalue_le_maxEigenvalue]
  calc ‖toEuclideanCLM Q (x - y)‖ ≤ ‖toEuclideanCLM Q‖ * ‖x - y‖ := (toEuclideanCLM Q).le_opNorm _
    _ = hSymm.maxEigenvalue * ‖x - y‖ := by rw [hnorm]

/-- Section II (`main.tex:169`): a strictly convex QP `f(x) = (1/2) xᵀ Q x + pᵀ x` with `Q ≻ 0` is
`λ_min(Q)`-strongly convex (Definition 2.2). -/
theorem qpObj_isAlphaStronglyConvex {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (p : EuclideanSpace ℝ ι) :
    IsAlphaStronglyConvex hQ.isHermitian.isSymm.minEigenvalue (qpObj Q p) := by
  have hSymm := hQ.isHermitian.isSymm
  rw [isAlphaStronglyConvex_iff]
  refine ⟨hQ.isSymm_minEigenvalue_pos, (contDiff_qpObj Q p).differentiable (by simp), fun x y ↦ ?_⟩
  rw [gradient_qpObj hSymm]
  have ht := qpObj_taylor hSymm p x y
  have hray : hSymm.minEigenvalue * ((y - x).ofLp ⬝ᵥ (y - x).ofLp) ≤
      (y - x).ofLp ⬝ᵥ (Q *ᵥ (y - x).ofLp) := hSymm.minEigenvalue_mul_dotProduct_le (y - x).ofLp
  have hdot : (y - x).ofLp ⬝ᵥ (y - x).ofLp = ‖x - y‖ ^ 2 := by
    rw [← norm_sub_rev y x, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hneg : ⟪qpGrad Q p x, y - x⟫ = -⟪qpGrad Q p x, x - y⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [hdot] at hray
  rw [hneg] at ht
  linarith

end HessianAndQPCurvature

/-! ### Convergence Rates for GD, Nesterov AGD, and Table 1 Bounds -/

section ConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Polyak–Łojasiewicz inequality for any `α`-strongly convex function:
`2 α (f x - f y) ≤ ‖∇ f(x)‖²` for all `x, y : E`. -/
theorem IsAlphaStronglyConvex.polyak_lojasiewicz {α : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (x y : E) :
    2 * α * (f x - f y) ≤ ‖gradient f x‖ ^ 2 := by
  have hα : 0 < α := hsc.pos
  have hsub := hsc.subgrad_le x y
  have hsq : 0 ≤ ‖gradient f x - α • (x - y)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow]
    at hsq
  nlinarith

/-- General Gradient Descent linear convergence for any `α`-strongly convex, `β`-smooth function
with step-size `η = 1 / β` (Table 1 / Bubeck 2015, `main.tex:171-182`):
`f(x_t) - f(x*) ≤ (1 - 1 / κ)^t * (f(x₀) - f(x*)) ≤ (β / 2) * ‖x₀ - x*‖² * exp(-t / κ)`. -/
theorem gdIter_suboptimality_le {α β : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (hsm : IsBetaSmooth β f)
    (hαβ : α ≤ β) {xStar : E} (hgradStar : gradient f xStar = 0) (x₀ : E) (t : ℕ) :
    f (gdIter f (1 / β) x₀ t) - f xStar ≤
      (β / 2) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / (β / α)) := by
  have hα : 0 < α := hsc.pos
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hmin : ∀ y, f xStar ≤ f y := fun y ↦ by
    have hg := hsc.quad_growth_of_grad_eq_zero hgradStar y
    nlinarith [sq_nonneg ‖y - xStar‖]
  have hstep : ∀ n, f (gdIter f (1 / β) x₀ (n + 1)) - f xStar ≤
      (1 - α / β) * (f (gdIter f (1 / β) x₀ n) - f xStar) := by
    intro n
    set x := gdIter f (1 / β) x₀ n
    have hdesc := hsm.quad_upper_bound hβ.le x (x - (1 / β) • gradient f x)
    have hsub : x - (1 / β) • gradient f x - x = -(1 / β) • gradient f x := by
      rw [neg_smul]
      abel
    have hinner : ⟪gradient f x, -(1 / β) • gradient f x⟫ = -(1 / β) * ‖gradient f x‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖-(1 / β) • gradient f x‖ ^ 2 = (1 / β) ^ 2 * ‖gradient f x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hβ), mul_pow]
    rw [hsub, hinner, hnorm] at hdesc
    have hsimp : -(1 / β) * ‖gradient f x‖ ^ 2 + (β / 2) * ((1 / β) ^ 2 * ‖gradient f x‖ ^ 2) =
        -(1 / (2 * β)) * ‖gradient f x‖ ^ 2 := by
      field_simp [hβ.ne']
      ring
    have hpl := hsc.polyak_lojasiewicz x xStar
    have hdiv : (α / β) * (f x - f xStar) ≤ (1 / (2 * β)) * ‖gradient f x‖ ^ 2 := by
      have h2β : 0 < 2 * β := by positivity
      have hmul : (α / β) * (f x - f xStar) = (2 * α * (f x - f xStar)) / (2 * β) := by
        field_simp [hβ.ne']
      rw [hmul, one_div_mul_eq_div]
      exact (div_le_div_iff_of_pos_right h2β).mpr hpl
    rw [gdIter_succ]
    linarith
  have hpow : f (gdIter f (1 / β) x₀ t) - f xStar ≤
      (1 - α / β) ^ t * (f x₀ - f xStar) := by
    induction t with
    | zero => simp
    | succ n ih =>
      have h1 : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
      calc f (gdIter f (1 / β) x₀ (n + 1)) - f xStar
          ≤ (1 - α / β) * (f (gdIter f (1 / β) x₀ n) - f xStar) := hstep n
        _ ≤ (1 - α / β) * ((1 - α / β) ^ n * (f x₀ - f xStar)) :=
            mul_le_mul_of_nonneg_left ih h1
        _ = (1 - α / β) ^ (n + 1) * (f x₀ - f xStar) := by rw [pow_succ']; ring
  have hexp : (1 - α / β) ^ t ≤ Real.exp (-(t : ℝ) / (β / α)) := by
    have hdiv_eq : (t : ℝ) / (β / α) = (t : ℝ) * (α / β) := by
      field_simp [hα.ne', hβ.ne']
    have hneg : -(t : ℝ) / (β / α) = -((t : ℝ) / (β / α)) := neg_div _ _
    rw [hneg]
    exact Real.one_sub_pow_le_exp ((div_le_one hβ).mpr hαβ) (le_of_eq hdiv_eq)
  have h0_nonneg : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hmin x₀)
  have h0_le : f x₀ - f xStar ≤ (β / 2) * ‖x₀ - xStar‖ ^ 2 :=
    hsm.sub_le_of_grad_eq_zero hβ.le hgradStar x₀
  calc f (gdIter f (1 / β) x₀ t) - f xStar
      ≤ (1 - α / β) ^ t * (f x₀ - f xStar) := hpow
    _ ≤ Real.exp (-(t : ℝ) / (β / α)) * (f x₀ - f xStar) :=
        mul_le_mul_of_nonneg_right hexp h0_nonneg
    _ ≤ Real.exp (-(t : ℝ) / (β / α)) * ((β / 2) * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h0_le (Real.exp_pos _).le
    _ = (β / 2) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / (β / α)) := mul_comm _ _

/-- Auxiliary Lyapunov / estimate-sequence iterate `z_t = ((1 + q) x_t - y_t) / q` for Nesterov's
constant-step Accelerated Gradient Descent (`q = 1 / √(β / α)`). -/
noncomputable def agdAuxZ (f : E → ℝ) (α β : ℝ) (x₀ : E) (t : ℕ) : E :=
  let q := 1 / Real.sqrt (β / α)
  (1 / q) • ((1 + q) • (agdIter f α β x₀ t).1 - (agdIter f α β x₀ t).2)

/-- At `t = 0`, the auxiliary Nesterov iterate equals `x₀`. -/
theorem agdAuxZ_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : E → ℝ) (x₀ : E) :
    agdAuxZ f α β x₀ 0 = x₀ := by
  have hq : 0 < 1 / Real.sqrt (β / α) := div_pos one_pos (Real.sqrt_pos.mpr (div_pos hβ hα))
  dsimp only [agdAuxZ]
  rw [agdIter_zero, add_smul, one_smul, add_sub_cancel_left, smul_smul, one_div_mul_cancel hq.ne',
    one_smul]

/-- Exact one-step recurrence for the Nesterov auxiliary iterate:
`z_{t+1} = (1 - q) z_t + q x_t - (q / α) ∇ f(x_t)`. -/
theorem agdAuxZ_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : E → ℝ) (x₀ : E) (t : ℕ) :
    let q := 1 / Real.sqrt (β / α)
    agdAuxZ f α β x₀ (t + 1) =
      (1 - q) • agdAuxZ f α β x₀ t + q • (agdIter f α β x₀ t).1 -
        (q / α) • gradient f (agdIter f α β x₀ t).1 := by
  intro q
  set κ := β / α
  have hκ : 0 < κ := div_pos hβ hα
  have hsqκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hq_pos : 0 < q := div_pos one_pos hsqκ
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h1q_ne : 1 + q ≠ 0 := by linarith
  have hq_sq : q ^ 2 = α / β := by
    dsimp only [q, κ]
    rw [div_pow, one_pow, Real.sq_sqrt hκ.le, one_div_div]
  have hγ : agdMomentum α β = (1 - q) / (1 + q) := by
    rw [agdMomentum_eq]
    dsimp only [q, κ]
    have hne1 : Real.sqrt (β / α) + 1 ≠ 0 := by linarith
    have hne2 : 1 + 1 / Real.sqrt (β / α) ≠ 0 := by positivity
    field_simp [hsqκ.ne', hne1, hne2]
  set x := (agdIter f α β x₀ t).1
  set y := (agdIter f α β x₀ t).2
  set y' := (agdIter f α β x₀ (t + 1)).2
  set g := gradient f x
  have hy' : y' = x - (1 / β) • g := agdIter_snd_succ f α β x₀ t
  have hx' : (agdIter f α β x₀ (t + 1)).1 = (1 + agdMomentum α β) • y' - agdMomentum α β • y :=
    agdIter_fst_succ f α β x₀ t
  have h1plusγ : (1 + q) * (1 + agdMomentum α β) = 2 := by
    rw [hγ]
    field_simp [h1q_ne]
    ring
  have hqγ : (1 + q) * agdMomentum α β = 1 - q := by
    rw [hγ]
    field_simp [h1q_ne]
  have hqz' : (1 + q) • (agdIter f α β x₀ (t + 1)).1 - y' = y' - (1 - q) • y := by
    rw [hx', smul_sub, smul_smul, smul_smul, h1plusγ, hqγ]
    have htwo : (2 : ℝ) • y' - y' = y' := by
      rw [two_smul, add_sub_cancel_right]
    calc (2 : ℝ) • y' - (1 - q) • y - y' = ((2 : ℝ) • y' - y') - (1 - q) • y := by abel
      _ = y' - (1 - q) • y := by rw [htwo]
  have hy_eq : y = (1 + q) • x - q • agdAuxZ f α β x₀ t := by
    change y = (1 + q) • x - q • ((1 / q) • ((1 + q) • x - y))
    rw [smul_smul, mul_one_div_cancel hq_ne, one_smul]
    abel
  have hlin : y' - (1 - q) • y =
      q • ((1 - q) • agdAuxZ f α β x₀ t + q • x - (q / α) • g) := by
    rw [hy', hy_eq, smul_sub, smul_smul, smul_smul, smul_sub, smul_add, smul_smul, smul_smul,
      smul_smul]
    have hc1 : 1 - (1 - q) * (1 + q) = q * q := by ring
    have hc2 : q * (q / α) = 1 / β := by
      have hq2 : q * q = α / β := by simpa [sq] using hq_sq
      calc q * (q / α) = (q * q) / α := by ring
        _ = (α / β) / α := by rw [hq2]
        _ = 1 / β := by field_simp [hα.ne', hβ.ne']
    have hcomb : x - ((1 - q) * (1 + q)) • x = (q * q) • x := by
      rw [← hc1, sub_smul, one_smul]
    rw [hc2]
    have hcomm : (1 - q) * q = q * (1 - q) := mul_comm _ _
    rw [hcomm]
    calc x - (1 / β) • g - (((1 - q) * (1 + q)) • x - (q * (1 - q)) • agdAuxZ f α β x₀ t)
        = (q * (1 - q)) • agdAuxZ f α β x₀ t + (x - ((1 - q) * (1 + q)) • x) - (1 / β) • g := by
            abel
      _ = (q * (1 - q)) • agdAuxZ f α β x₀ t + (q * q) • x - (1 / β) • g := by rw [hcomb]
  change (1 / q) • ((1 + q) • (agdIter f α β x₀ (t + 1)).1 - y') = _
  rw [hqz', hlin, smul_smul, one_div_mul_cancel hq_ne, one_smul]

/-- One-step Lyapunov contraction for Nesterov's Accelerated Gradient Descent (Bubeck 2015,
Theorem 3.18; Algorithm 1 in plaintext, `main.tex:176, 292-311`):
`V_{t+1} ≤ (1 - 1 / √κ) V_t`, where `V_t = (f(y_t) - f(x*)) + (α / 2) ‖z_t - x*‖²`. -/
theorem agdIter_lyapunov_step {α β : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (hsm : IsBetaSmooth β f)
    (hαβ : α ≤ β) (xStar x₀ : E) (t : ℕ) :
    let q := 1 / Real.sqrt (β / α)
    (f (agdIter f α β x₀ (t + 1)).2 - f xStar) +
        (α / 2) * ‖agdAuxZ f α β x₀ (t + 1) - xStar‖ ^ 2 ≤
      (1 - q) * ((f (agdIter f α β x₀ t).2 - f xStar) +
        (α / 2) * ‖agdAuxZ f α β x₀ t - xStar‖ ^ 2) := by
  intro q
  have hα : 0 < α := hsc.pos
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hκ_ge : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hsqκ_ge : 1 ≤ Real.sqrt (β / α) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ_ge
  have hq_pos : 0 < q := div_pos one_pos (lt_of_lt_of_le zero_lt_one hsqκ_ge)
  have hq_le : q ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one hsqκ_ge)).mpr hsqκ_ge
  have hq_sq : q ^ 2 = α / β := by
    dsimp only [q]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div_div]
  set x := (agdIter f α β x₀ t).1
  set y := (agdIter f α β x₀ t).2
  set y' := (agdIter f α β x₀ (t + 1)).2
  set z := agdAuxZ f α β x₀ t
  set z' := agdAuxZ f α β x₀ (t + 1)
  set g := gradient f x
  -- Step 1: β-smoothness descent from x to y' = x - (1 / β) g.
  have hdesc : f y' ≤ f x - (1 / (2 * β)) * ‖g‖ ^ 2 := by
    have h := hsm.quad_upper_bound hβ.le x y'
    have hsub : y' - x = -(1 / β) • g := by
      have hy' : y' = x - (1 / β) • g := agdIter_snd_succ f α β x₀ t
      rw [hy', neg_smul]
      abel
    have hinner : ⟪g, -(1 / β) • g⟫ = -(1 / β) * ‖g‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖-(1 / β) • g‖ ^ 2 = (1 / β) ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hβ), mul_pow]
    rw [hsub, hinner, hnorm] at h
    have halg : -(1 / β) * ‖g‖ ^ 2 + (β / 2) * ((1 / β) ^ 2 * ‖g‖ ^ 2) =
        -(1 / (2 * β)) * ‖g‖ ^ 2 := by
      field_simp [hβ.ne']
      ring
    linarith
  -- Step 2: Combine α-strong convexity at (x, y) and (x, xStar).
  have hsc_y : f x - f y ≤ ⟪g, x - y⟫ := by
    have h := hsc.subgrad_le x y
    nlinarith [sq_nonneg ‖x - y‖]
  have hsc_star : f x - f xStar ≤ ⟪g, x - xStar⟫ - (α / 2) * ‖x - xStar‖ ^ 2 :=
    hsc.subgrad_le x xStar
  set w : E := (1 - q) • (z - xStar) + q • (x - xStar)
  have hx_sub_y : x - y = q • (z - x) := by
    have hz : z = (1 / q) • ((1 + q) • x - y) := rfl
    have hqz : q • z = (1 + q) • x - y := by
      rw [hz, smul_smul, mul_one_div_cancel hq_pos.ne', one_smul]
    rw [smul_sub, hqz, add_smul, one_smul]
    abel
  have hcomb_vec : (1 - q) • (x - y) + q • (x - xStar) = q • w := by
    rw [hx_sub_y, smul_smul, smul_add, smul_smul, smul_smul, smul_sub, smul_sub, smul_sub]
    have hc1 : (1 - q) * q = q * (1 - q) := mul_comm _ _
    have hsum : q • x - q • xStar - (q * (1 - q)) • x = (q * q) • x - q • xStar := by
      have : q - q * (1 - q) = q * q := by ring
      calc q • x - q • xStar - (q * (1 - q)) • x
          = (q • x - (q * (1 - q)) • x) - q • xStar := by abel
        _ = (q - q * (1 - q)) • x - q • xStar := by rw [sub_smul]
        _ = (q * q) • x - q • xStar := by rw [this]
    have hsum2 : (q * (1 - q)) • z - (q * (1 - q)) • xStar + ((q * q) • x - (q * q) • xStar) =
        (q * (1 - q)) • z + (q * q) • x - q • xStar := by
      have : q * (1 - q) + q * q = q := by ring
      calc (q * (1 - q)) • z - (q * (1 - q)) • xStar + ((q * q) • x - (q * q) • xStar)
          = (q * (1 - q)) • z + (q * q) • x - ((q * (1 - q)) • xStar + (q * q) • xStar) := by abel
        _ = (q * (1 - q)) • z + (q * q) • x - (q * (1 - q) + q * q) • xStar := by rw [add_smul]
        _ = (q * (1 - q)) • z + (q * q) • x - q • xStar := by rw [this]
    rw [hc1, smul_sub (q * q), hsum2]
    calc (q * (1 - q)) • z - (q * (1 - q)) • x + (q • x - q • xStar)
        = (q * (1 - q)) • z + (q • x - q • xStar - (q * (1 - q)) • x) := by abel
      _ = (q * (1 - q)) • z + ((q * q) • x - q • xStar) := by rw [hsum]
      _ = (q * (1 - q)) • z + (q * q) • x - q • xStar := by abel
  have hcomb_f : f x - (1 - q) * f y - q * f xStar ≤
      q * ⟪g, w⟫ - q * (α / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsc_y (sub_nonneg.mpr hq_le)
    have h2 := mul_le_mul_of_nonneg_left hsc_star hq_pos.le
    have hinner_comb : (1 - q) * ⟪g, x - y⟫ + q * ⟪g, x - xStar⟫ = q * ⟪g, w⟫ := by
      calc (1 - q) * ⟪g, x - y⟫ + q * ⟪g, x - xStar⟫
          = ⟪g, (1 - q) • (x - y) + q • (x - xStar)⟫ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = ⟪g, q • w⟫ := by rw [hcomb_vec]
        _ = q * ⟪g, w⟫ := inner_smul_right _ _ _
    linarith
  -- Step 3: Expand ‖z' - xStar‖² = ‖w - (q / α) g‖² and apply convexity of ‖·‖².
  have hz'_sub : z' - xStar = w - (q / α) • g := by
    have hrec := agdAuxZ_succ hα hβ f x₀ t
    change z' = (1 - q) • z + q • x - (q / α) • g at hrec
    rw [hrec]
    dsimp only [w]
    rw [smul_sub, smul_sub]
    have hsum : (1 - q) • xStar + q • xStar = xStar := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - q) • z + q • x - (q / α) • g - xStar
        = (1 - q) • z + q • x - ((1 - q) • xStar + q • xStar) - (q / α) • g := by
            rw [hsum]; abel
      _ = (1 - q) • z - (1 - q) • xStar + (q • x - q • xStar) - (q / α) • g := by abel
  have hnorm_z' : (α / 2) * ‖z' - xStar‖ ^ 2 =
      (α / 2) * ‖w‖ ^ 2 - q * ⟪g, w⟫ + (1 / (2 * β)) * ‖g‖ ^ 2 := by
    have hwg : ⟪w, g⟫ = ⟪g, w⟫ := real_inner_comm g w
    rw [hz'_sub, norm_sub_sq_real, inner_smul_right, hwg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos hq_pos hα), mul_pow]
    have hcoeff1 : (α / 2) * (2 * ((q / α) * ⟪g, w⟫)) = q * ⟪g, w⟫ := by
      field_simp [hα.ne']
    have hcoeff2 : (α / 2) * ((q / α) ^ 2 * ‖g‖ ^ 2) = (1 / (2 * β)) * ‖g‖ ^ 2 := by
      rw [div_pow, hq_sq]
      field_simp [hα.ne', hβ.ne']
    linarith
  have hconv_w : ‖w‖ ^ 2 ≤ (1 - q) * ‖z - xStar‖ ^ 2 + q * ‖x - xStar‖ ^ 2 := by
    have hdiff_sq : ‖(z - xStar) - (x - xStar)‖ ^ 2 =
        ‖z - xStar‖ ^ 2 - 2 * ⟪z - xStar, x - xStar⟫ + ‖x - xStar‖ ^ 2 :=
      norm_sub_sq_real (z - xStar) (x - xStar)
    have hsq : ‖w‖ ^ 2 = (1 - q) * ‖z - xStar‖ ^ 2 + q * ‖x - xStar‖ ^ 2 -
        (1 - q) * q * ‖(z - xStar) - (x - xStar)‖ ^ 2 := by
      dsimp only [w]
      rw [norm_add_sq_real, hdiff_sq, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq_le), abs_of_pos hq_pos,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hnonneg : 0 ≤ (1 - q) * q * ‖(z - xStar) - (x - xStar)‖ ^ 2 := by
      have : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
      positivity
    linarith
  have hconv_scaled : (α / 2) * ‖w‖ ^ 2 ≤
      (1 - q) * ((α / 2) * ‖z - xStar‖ ^ 2) + q * (α / 2) * ‖x - xStar‖ ^ 2 := by
    nlinarith
  linarith

/-- Exponential convergence rate of Nesterov's Accelerated Gradient Descent (Table 1 & Algorithm 1
in plaintext, `main.tex:176, 292-311`):
`f(y_t) - f(x*) ≤ ((α + β) / 2) * ‖x₀ - x*‖² * exp(-t / √κ)`. -/
theorem agdIter_suboptimality_le {α β : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (hsm : IsBetaSmooth β f)
    (hαβ : α ≤ β) {xStar : E} (hgradStar : gradient f xStar = 0) (x₀ : E) (t : ℕ) :
    f (agdIter f α β x₀ t).2 - f xStar ≤
      ((α + β) / 2) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt (β / α)) := by
  have hα : 0 < α := hsc.pos
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set q := 1 / Real.sqrt (β / α)
  have hκ_ge : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hsqκ_ge : 1 ≤ Real.sqrt (β / α) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ_ge
  have hq_pos : 0 < q := div_pos one_pos (lt_of_lt_of_le zero_lt_one hsqκ_ge)
  have hq_le : q ≤ 1 := (div_le_one (lt_of_lt_of_le zero_lt_one hsqκ_ge)).mpr hsqκ_ge
  have hlyap : ∀ n,
      (f (agdIter f α β x₀ n).2 - f xStar) +
        (α / 2) * ‖agdAuxZ f α β x₀ n - xStar‖ ^ 2 ≤
      (1 - q) ^ n * ((f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2) := by
    intro n
    induction n with
    | zero =>
      rw [agdIter_zero, agdAuxZ_zero hα hβ, pow_zero, one_mul]
    | succ k ih =>
      have hstep := agdIter_lyapunov_step hsc hsm hαβ xStar x₀ k
      calc (f (agdIter f α β x₀ (k + 1)).2 - f xStar) +
            (α / 2) * ‖agdAuxZ f α β x₀ (k + 1) - xStar‖ ^ 2
          ≤ (1 - q) * ((f (agdIter f α β x₀ k).2 - f xStar) +
              (α / 2) * ‖agdAuxZ f α β x₀ k - xStar‖ ^ 2) := hstep
        _ ≤ (1 - q) * ((1 - q) ^ k * ((f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq_le)
        _ = (1 - q) ^ (k + 1) * ((f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2) := by
            rw [pow_succ']; ring
  have hinit_nonneg : 0 ≤ (f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2 := by
    have hg := hsc.quad_growth_of_grad_eq_zero hgradStar x₀
    nlinarith [sq_nonneg ‖x₀ - xStar‖]
  have hinit_le : (f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2 ≤
      ((α + β) / 2) * ‖x₀ - xStar‖ ^ 2 := by
    have hsm0 := hsm.sub_le_of_grad_eq_zero hβ.le hgradStar x₀
    linarith
  have hexp : (1 - q) ^ t ≤ Real.exp (-(t : ℝ) / Real.sqrt (β / α)) := by
    have hneg : -(t : ℝ) / Real.sqrt (β / α) = -((t : ℝ) / Real.sqrt (β / α)) := neg_div _ _
    have heq : (t : ℝ) / Real.sqrt (β / α) = (t : ℝ) * q := by
      dsimp only [q]
      ring
    rw [hneg]
    exact Real.one_sub_pow_le_exp hq_le (le_of_eq heq)
  have hterm_nonneg : 0 ≤ (α / 2) * ‖agdAuxZ f α β x₀ t - xStar‖ ^ 2 := by positivity
  calc f (agdIter f α β x₀ t).2 - f xStar
      ≤ (f (agdIter f α β x₀ t).2 - f xStar) +
          (α / 2) * ‖agdAuxZ f α β x₀ t - xStar‖ ^ 2 := by linarith
    _ ≤ (1 - q) ^ t * ((f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2) := hlyap t
    _ ≤ Real.exp (-(t : ℝ) / Real.sqrt (β / α)) *
          ((f x₀ - f xStar) + (α / 2) * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp hinit_nonneg
    _ ≤ Real.exp (-(t : ℝ) / Real.sqrt (β / α)) * (((α + β) / 2) * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinit_le (Real.exp_pos _).le
    _ = ((α + β) / 2) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt (β / α)) :=
        mul_comm _ _

/-- Squared distance bound for Nesterov AGD `y_t` iterates:
`‖y_t - x*‖² ≤ (κ + 1) * ‖x₀ - x*‖² * exp(-t / √κ)`. -/
theorem agdIter_norm_sq_le {α β : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (hsm : IsBetaSmooth β f)
    (hαβ : α ≤ β) {xStar : E} (hgradStar : gradient f xStar = 0) (x₀ : E) (t : ℕ) :
    ‖(agdIter f α β x₀ t).2 - xStar‖ ^ 2 ≤
      (β / α + 1) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt (β / α)) := by
  have hα : 0 < α := hsc.pos
  have hgrow := hsc.quad_growth_of_grad_eq_zero hgradStar (agdIter f α β x₀ t).2
  have hsub := agdIter_suboptimality_le hsc hsm hαβ hgradStar x₀ t
  have hle : (α / 2) * ‖(agdIter f α β x₀ t).2 - xStar‖ ^ 2 ≤
      (α / 2) * ((β / α + 1) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt (β / α))) := by
    have heq : ((α + β) / 2) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt (β / α)) =
        (α / 2) * ((β / α + 1) * ‖x₀ - xStar‖ ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt (β / α))) := by
      field_simp [hα.ne']
      ring
    linarith
  exact le_of_mul_le_mul_left hle (by positivity)

/-- Both the `y_t` and `x_t` sequences of Nesterov's Accelerated Gradient Descent converge to the
unique minimizer `x*`. -/
theorem agdIter_tendsto_minimizer {α β : ℝ} {f : E → ℝ}
    (hsc : IsAlphaStronglyConvex α f) (hsm : IsBetaSmooth β f)
    (hαβ : α ≤ β) {xStar : E} (hgradStar : gradient f xStar = 0) (x₀ : E) :
    Tendsto (fun t ↦ (agdIter f α β x₀ t).2) atTop (𝓝 xStar) ∧
      Tendsto (fun t ↦ (agdIter f α β x₀ t).1) atTop (𝓝 xStar) := by
  have hα : 0 < α := hsc.pos
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hsqκ_pos : 0 < Real.sqrt (β / α) := Real.sqrt_pos.mpr (div_pos hβ hα)
  have hexp_zero : Tendsto (fun t : ℕ ↦ Real.exp (-(t : ℝ) / Real.sqrt (β / α))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℕ ↦ -(t : ℝ) / Real.sqrt (β / α)) atTop atBot := by
      have h1 : Tendsto (fun t : ℕ ↦ (t : ℝ) / Real.sqrt (β / α)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_div_const hsqκ_pos)
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h1
    exact Real.tendsto_exp_atBot.comp hlin
  have hy_sq : Tendsto (fun t ↦ ‖(agdIter f α β x₀ t).2 - xStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun t ↦ agdIter_norm_sq_le hsc hsm hαβ hgradStar x₀ t) ?_
    simpa only [mul_zero] using hexp_zero.const_mul ((β / α + 1) * ‖x₀ - xStar‖ ^ 2)
  have hy_norm : Tendsto (fun t ↦ ‖(agdIter f α β x₀ t).2 - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hy_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hy_lim : Tendsto (fun t ↦ (agdIter f α β x₀ t).2) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hy_norm
  refine ⟨hy_lim, ?_⟩
  have hshift : Tendsto (fun t ↦ (agdIter f α β x₀ (t + 1)).1) atTop (𝓝 xStar) := by
    have h1 : Tendsto (fun t ↦ (1 + agdMomentum α β) • (agdIter f α β x₀ (t + 1)).2 -
        agdMomentum α β • (agdIter f α β x₀ t).2) atTop
        (𝓝 ((1 + agdMomentum α β) • xStar - agdMomentum α β • xStar)) :=
      ((hy_lim.comp (tendsto_add_atTop_nat 1)).const_smul (1 + agdMomentum α β)).sub
        (hy_lim.const_smul (agdMomentum α β))
    have hxstar_eq : (1 + agdMomentum α β) • xStar - agdMomentum α β • xStar = xStar := by
      rw [add_smul, one_smul, add_sub_cancel_right]
    rw [hxstar_eq] at h1
    have hfst : (fun t ↦ (agdIter f α β x₀ (t + 1)).1) =
        fun t ↦ (1 + agdMomentum α β) • (agdIter f α β x₀ (t + 1)).2 -
          agdMomentum α β • (agdIter f α β x₀ t).2 :=
      funext fun t ↦ agdIter_fst_succ f α β x₀ t
    rw [hfst]
    exact h1
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Table 1 (`tbl:algoComparison`, `main.tex:178`)**: GD iteration-complexity bound. If
`t ≥ κ * log (R² / ε)`, then `R² * exp(-t / κ) ≤ ε`, reusing
`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds.Real.mul_exp_neg_le_of_log`. -/
theorem gd_table1_iterations_le {R κ ε : ℝ} {t : ℕ}
    (hR : 0 < R) (hκ : 0 < κ) (hε : 0 < ε)
    (ht : κ * Real.log (R ^ 2 / ε) ≤ t) :
    R ^ 2 * Real.exp (-(t : ℝ) / κ) ≤ ε := by
  have hinv_pos : 0 < 1 / κ := div_pos one_pos hκ
  have ht' : Real.log (R ^ 2 / ε) / (1 / κ) ≤ (t : ℝ) := by
    rwa [one_div, div_inv_eq_mul, mul_comm]
  have h := Real.mul_exp_neg_le_of_log (le_refl (R ^ 2)) (sq_pos_of_pos hR) hinv_pos hε ht'
  have hexp : -(1 / κ * (t : ℝ)) = -(t : ℝ) / κ := by ring
  rwa [hexp] at h

/-- **Table 1 (`tbl:algoComparison`, `main.tex:176`)**: AGD iteration-complexity bound. If
`t ≥ √κ * log (R² / ε)`, then `R² * exp(-t / √κ) ≤ ε`, reusing
`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds.Real.mul_exp_neg_le_of_log`. -/
theorem agd_table1_iterations_le {R κ ε : ℝ} {t : ℕ}
    (hR : 0 < R) (hκ : 0 < κ) (hε : 0 < ε)
    (ht : Real.sqrt κ * Real.log (R ^ 2 / ε) ≤ t) :
    R ^ 2 * Real.exp (-(t : ℝ) / Real.sqrt κ) ≤ ε := by
  have hsqκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hinv_pos : 0 < 1 / Real.sqrt κ := div_pos one_pos hsqκ
  have ht' : Real.log (R ^ 2 / ε) / (1 / Real.sqrt κ) ≤ (t : ℝ) := by
    rwa [one_div, div_inv_eq_mul, mul_comm]
  have h := Real.mul_exp_neg_le_of_log (le_refl (R ^ 2)) (sq_pos_of_pos hR) hinv_pos hε ht'
  have hexp : -(1 / Real.sqrt κ * (t : ℝ)) = -(t : ℝ) / Real.sqrt κ := by ring
  rwa [hexp] at h

end ConvergenceRates

end Papers.arxiv_2309_01559

end
