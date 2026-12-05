/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.CoordinateDescent.AcceleratedDescent
public import PaperLib.Optimization.CoordinateDescent.BlockDescent
public import Papers.arxiv_2310_17338.BregmanRegularity

import PaperLib.Optimization.MonotoneOperator.Yosida
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dual Formulation, Strong Duality, and Block Bregman–Kaczmarz Algorithms (BK and ARBK)

Section 3 of Tondji, Necoara, and Lorenz, *Acceleration and restart for the randomized
Bregman-Kaczmarz method* (`arXiv:2310.17338`):

- Consistent linear systems `A x = b` (`matrixCLM A x = b`) and strongly convex primal optimization
  `min_{A x = b} f(x)` with unique primal solution `Papers.arxiv_2310_17338.primalSol`.
- Conjugate potential `Papers.arxiv_2310_17338.conjReal` and conjugate gradient
  `Papers.arxiv_2310_17338.conjGrad`, unconstrained Fenchel dual objective
  `Papers.arxiv_2310_17338.dualObj`, dual optimal value `Papers.arxiv_2310_17338.dualOptVal`,
  optimal set `Papers.arxiv_2310_17338.dualOptSet`, strong duality, and the primal-dual optimality
  system `A x̂ = b, x̂ = ∇ f*(Aᵀ ŷ)`.
- Exact dual gradient `∇ Ψ(y) = A ∇ f*(Aᵀ y) - b`, global Lipschitz constant `‖A‖₂² / σ`, and
  blockwise Lipschitz constants `L_i = ‖A_{(i)}‖₂² / σ` (along with positivity under nonzero rows
  and Frobenius trace identity at `M = m`).
- Primal–dual Bregman distance identity `D_f^{d^k}(x^k, x̂) = Ψ(y^k) - Ψ̂`
  (`Papers.arxiv_2310_17338.subgradBregmanDiv_eq_dualObj_sub`).
- Block Bregman–Kaczmarz (`BK`, Algorithm 1), Accelerated Randomized Bregman–Kaczmarz (`ARBK`,
  Algorithm 2), primal–dual trajectory equivalences, constant-`θ_k = M⁻¹` reduction to `BK`, and
  the primal-only `ARBK` trajectory using the repaired transpose block `A_{(i)}ᵀ = Aᵀ U_i`.

## Main declarations

- `Papers.arxiv_2310_17338.matrixCLM`, `Papers.arxiv_2310_17338.blockMatrixCLM`,
  `Papers.arxiv_2310_17338.blockLip`,
  `Papers.arxiv_2310_17338.sum_blockLip_id_eq_frobenius_norm_sq`
- `Papers.arxiv_2310_17338.conjReal`, `Papers.arxiv_2310_17338.conjGrad`,
  `Papers.arxiv_2310_17338.IsPrimalOpt`, `Papers.arxiv_2310_17338.primalSol`,
  `Papers.arxiv_2310_17338.dualObj`, `Papers.arxiv_2310_17338.dualOptVal`,
  `Papers.arxiv_2310_17338.dualOptSet`, `Papers.arxiv_2310_17338.dualGrad`
- `Papers.arxiv_2310_17338.exists_dualOpt_and_primalDual_eq`,
  `Papers.arxiv_2310_17338.hasGradientAt_dualObj`,
  `Papers.arxiv_2310_17338.hasLipschitzGrad_dualObj`,
  `Papers.arxiv_2310_17338.hasBlockLipschitzGrad_dualObj`,
  `Papers.arxiv_2310_17338.subgradBregmanDiv_eq_dualObj_sub`
- `Papers.arxiv_2310_17338.bkDualStep`, `Papers.arxiv_2310_17338.bkDualIter`,
  `Papers.arxiv_2310_17338.bkPrimalStep`, `Papers.arxiv_2310_17338.bkPrimalD`,
  `Papers.arxiv_2310_17338.bkPrimalX`, `Papers.arxiv_2310_17338.bkPrimal_eq_dual`
- `Papers.arxiv_2310_17338.arbkDualY`, `Papers.arxiv_2310_17338.arbkDualZ`,
  `Papers.arxiv_2310_17338.arbkDualV`, `Papers.arxiv_2310_17338.arbkPrimalD`,
  `Papers.arxiv_2310_17338.arbkPrimalX`, `Papers.arxiv_2310_17338.arbkPrimal_eq_dual`,
  `Papers.arxiv_2310_17338.arbk_const_theta_eq_bk`,
  `Papers.arxiv_2310_17338.arbkPrimalOnlyStep`,
  `Papers.arxiv_2310_17338.arbkPrimalOnlyIter`,
  `Papers.arxiv_2310_17338.arbkPrimalOnly_eq_dual`

## Source correspondence

Corresponds to `arbk_new.tex` (Section 3, lines 410–558):
- `\label{eq:LS}`, `\label{eq:opt_sol}`
- `\label{eq:dual_grad}`, `\label{lm:IterateNormSuboptDual}`
- `\label{eq:bcd}`, `\label{alg:BK}`
- `\label{eq:approx}`, Remarks 3.2–3.3 (lines 537–558)

## Formalization Notes

- Section 3 prose (line 428) prints `\Psi(y) = -f^*(\mathbf{A}^\top y) + b^\top y` while
  `\label{eq:DP}` (line 420) defines `\Psi(y) = f^*(\mathbf{A}^\top y) - b^\top y`; all results here
  use `\label{eq:DP}`.
- The primal-only ARBK remark (line 553) applies `\mathbf{U}_i` instead of
  `\mathbf{A}_{(i)}^\top = \mathbf{A}^\top \mathbf{U}_i` in updating `t^{k+1}`;
  `Papers.arxiv_2310_17338.arbkPrimalOnlyIter` formalizes the corrected
  `\mathbf{A}_{(i)}^\top` update.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section MatrixOperators

variable {m n M : ℕ}

/-- Continuous linear map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` associated to
a real `m × n` matrix `A`. -/
noncomputable def matrixCLM (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin.toContinuousLinearMap

/-- Defining formula for `Papers.arxiv_2310_17338.matrixCLM`. -/
theorem matrixCLM_def (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixCLM A = A.toEuclideanLin.toContinuousLinearMap :=
  rfl

/-- Evaluation of `matrixCLM A` at `x : EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem matrixCLM_apply (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  rfl

/-- Adjoint of `matrixCLM A` coincides with `matrixCLM Aᵀ`. -/
@[simp, grind =]
theorem matrixCLM_adjoint (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrixCLM A).adjoint = matrixCLM Aᵀ := by
  ext1 y
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := Optimization.isAdjointPair_toEuclideanLin_transpose A x y
  simpa [matrixCLM_def] using h

/-- Row-block operator `A_{(i)} = U_i† ∘ A` corresponding to row partition
`blockOf : Fin m → Fin M`. -/
noncomputable def blockMatrixCLM (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (i : Fin M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Optimization.partitionBlockIndex blockOf i) :=
  (Optimization.partitionBlockU blockOf i).adjoint.comp (matrixCLM A)

/-- Defining formula for `Papers.arxiv_2310_17338.blockMatrixCLM`. -/
theorem blockMatrixCLM_def (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M) (i : Fin M) :
    blockMatrixCLM A blockOf i =
      (Optimization.partitionBlockU blockOf i).adjoint.comp (matrixCLM A) :=
  rfl

/-- Coordinate evaluation of `blockMatrixCLM A blockOf i`. -/
@[simp, grind =]
theorem blockMatrixCLM_apply (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (i : Fin M) (x : EuclideanSpace ℝ (Fin n))
    (r : Optimization.partitionBlockIndex blockOf i) :
    blockMatrixCLM A blockOf i x r = (matrixCLM A x) r.1 :=
  Optimization.adjoint_partitionBlockU_apply blockOf i (matrixCLM A x) r

/-- Blockwise dual Lipschitz constant `L_i = ‖A_{(i)}‖₂²` (for `1`-strongly convex `f`). -/
noncomputable def blockLip (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M)
    (i : Fin M) : ℝ :=
  ‖blockMatrixCLM A blockOf i‖ ^ 2

/-- Defining formula for `Papers.arxiv_2310_17338.blockLip`. -/
theorem blockLip_def (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M) (i : Fin M) :
    blockLip A blockOf i = ‖blockMatrixCLM A blockOf i‖ ^ 2 :=
  rfl

/-- Nonnegativity of `blockLip A blockOf i`. -/
theorem blockLip_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (blockOf : Fin m → Fin M) (i : Fin M) :
    0 ≤ blockLip A blockOf i :=
  sq_nonneg _

/-- Positivity of `blockLip A blockOf i` when every row of `A` is nonzero and `blockOf` is
surjective. -/
theorem blockLip_pos (A : Matrix (Fin m) (Fin n) ℝ) (hrow : ∀ r : Fin m, ∃ c : Fin n, A r c ≠ 0)
    (blockOf : Fin m → Fin M) (hsurj : Function.Surjective blockOf) (i : Fin M) :
    0 < blockLip A blockOf i := by
  simpa [blockLip_def, blockMatrixCLM_def, matrixCLM_def] using
    Optimization.matrixBlockNormSq_pos A hrow blockOf hsurj i

/-- Sum of singleton row Lipschitz constants equals the squared Frobenius norm:
`∑ i, blockLip A id i = ‖A‖_F^2`. -/
theorem sum_blockLip_id_eq_frobenius_norm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, blockLip A id i = ‖A‖ ^ 2 := by
  have hrow_norm : ∀ i : Fin m,
      ‖blockMatrixCLM A id i‖ = Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := fun i ↦ by
    let T := blockMatrixCLM A id i
    let rowVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ A i j)
    have hTeval : ∀ x : EuclideanSpace ℝ (Fin n),
        T x = WithLp.toLp 2 (fun _ : Optimization.partitionBlockIndex id i ↦ ⟪rowVec, x⟫_ℝ) := by
      intro x
      ext r
      have hr : r.1 = i := r.2
      simp only [T, blockMatrixCLM_def, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Optimization.adjoint_partitionBlockU_apply, matrixCLM_apply, hr, Matrix.mulVec,
        dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hnorm_row : ‖rowVec‖ = Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp [rowVec, Real.norm_eq_abs, sq_abs]
    have hnorm_T_eq : ∀ x : EuclideanSpace ℝ (Fin n), ‖T x‖ = |⟪rowVec, x⟫_ℝ| := fun x ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ r : Optimization.partitionBlockIndex (id : Fin m → Fin m) i,
          ‖(T x) r‖ ^ 2 = |⟪rowVec, x⟫_ℝ| ^ 2 := by
        rw [Finset.sum_eq_single (⟨i, rfl⟩ : Optimization.partitionBlockIndex id i)]
        · simp [hTeval x, Real.norm_eq_abs, sq_abs]
        · intro r _ hr; exact absurd (Subtype.ext r.2) hr
        · intro hi
          exact absurd (Finset.mem_univ (⟨i, rfl⟩ : Optimization.partitionBlockIndex id i)) hi
      rw [hsum, Real.sqrt_sq (abs_nonneg _)]
    have hnorm_eq : ‖T‖ = ‖rowVec‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        rw [hnorm_T_eq]
        exact abs_real_inner_le_norm rowVec x
      · by_cases hr0 : rowVec = 0
        · rw [hr0, norm_zero]; exact norm_nonneg _
        · have hpos : 0 < ‖rowVec‖ := norm_pos_iff.mpr hr0
          have hop := T.le_opNorm rowVec
          rw [hnorm_T_eq, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hop
          exact le_of_mul_le_mul_right hop hpos
    exact hnorm_eq.trans hnorm_row
  have hterm : ∀ i : Fin m, blockLip A id i = ∑ j : Fin n, (A i j) ^ 2 := fun i ↦ by
    rw [blockLip_def, hrow_norm i, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

end MatrixOperators

section ConjugateAndPrimalDual

/-- Real-valued Fenchel conjugate `(f*(w)).toReal` on an inner product space `E`. -/
noncomputable def conjReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (w : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) w).toReal

/-- Defining formula for `Papers.arxiv_2310_17338.conjReal`. -/
theorem conjReal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (w : E) :
    conjReal f w = (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) w).toReal :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.conjReal`. -/
@[simp, grind =]
theorem conjReal_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (w : E) :
    conjReal f w = (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) w).toReal :=
  rfl

/-- Gradient of the real-valued Fenchel conjugate `∇ f*(w)`. -/
noncomputable def conjGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (w : E) : E :=
  gradient (conjReal f) w

/-- Defining formula for `Papers.arxiv_2310_17338.conjGrad`. -/
theorem conjGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (w : E) :
    conjGrad f w = gradient (conjReal f) w :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.conjGrad`. -/
@[simp, grind =]
theorem conjGrad_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (w : E) :
    conjGrad f w = gradient (conjReal f) w :=
  rfl

section StrongConvexConjugateAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `conjReal f` has Fréchet gradient `conjGrad f w` at every `w` for `σ`-strongly convex `f`. -/
theorem hasGradientAt_conjReal {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (w : E) :
    HasGradientAt (conjReal f) (conjGrad f w) w :=
  (strongConvexOn_fenchelConjugate_spec hσ hf).2.2.1 w

/-- `conjReal f` has `σ⁻¹`-Lipschitz gradient `conjGrad f` for `σ`-strongly convex `f` (`σ > 0`). -/
theorem hasLipschitzGrad_conjReal {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) :
    TauCeti.HasLipschitzGrad σ⁻¹ (conjReal f) (conjGrad f) :=
  (strongConvexOn_fenchelConjugate_spec hσ hf).2.2.2.1

/-- Subgradient inversion equivalence `w ∈ ∂f(y) ↔ conjGrad f w = y`. -/
theorem mem_hilbertSubdiff_iff_conjGrad_eq {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (w y : E) :
    w ∈ Optimization.hilbertSubdiff f y ↔ conjGrad f w = y :=
  (strongConvexOn_fenchelConjugate_spec hσ hf).2.2.2.2.2.1 w y

/-- Every dual point `w` belongs to `∂f(∇ f*(w))` when `f` is `σ`-strongly convex (`σ > 0`). -/
theorem conjGrad_mem_hilbertSubdiff {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (w : E) :
    w ∈ Optimization.hilbertSubdiff f (conjGrad f w) :=
  (mem_hilbertSubdiff_iff_conjGrad_eq hσ hf w (conjGrad f w)).mpr rfl

/-- Exact `conjReal` formula for `sparseBregmanObj lam` (`0 ≤ lam`). -/
theorem conjReal_sparseBregmanObj {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ (Fin n)) :
    conjReal (sparseBregmanObj lam) w =
      (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam w‖ ^ 2 :=
  (gradient_fenchelConjugate_sparseBregmanObj hlam).1 w

/-- Exact `conjGrad` formula for `sparseBregmanObj lam` (`0 ≤ lam`). -/
theorem conjGrad_sparseBregmanObj {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    conjGrad (sparseBregmanObj lam : EuclideanSpace ℝ (Fin n) → ℝ) =
      EuclideanSpace.softThreshold lam := by
  funext w
  rw [conjGrad_apply]
  have h : HasGradientAt (conjReal (sparseBregmanObj lam))
      (EuclideanSpace.softThreshold lam w) w :=
    (gradient_fenchelConjugate_sparseBregmanObj hlam).2.1 w
  exact h.gradient

end StrongConvexConjugateAPI

variable {m n M : ℕ}

/-- Primal optimality predicate for `min_{A x = b} f(x)`. -/
def IsPrimalOpt (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  matrixCLM A x = b ∧ ∀ z : EuclideanSpace ℝ (Fin n), matrixCLM A z = b → f x ≤ f z

/-- Defining formula for `Papers.arxiv_2310_17338.IsPrimalOpt`. -/
theorem isPrimalOpt_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsPrimalOpt A b f x =
      (matrixCLM A x = b ∧ ∀ z : EuclideanSpace ℝ (Fin n), matrixCLM A z = b → f x ≤ f z) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2310_17338.IsPrimalOpt`. -/
@[simp, grind =]
theorem isPrimalOpt_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsPrimalOpt A b f x ↔
      matrixCLM A x = b ∧ ∀ z : EuclideanSpace ℝ (Fin n), matrixCLM A z = b → f x ≤ f z :=
  Iff.rfl

/-- Uniqueness of primal minimizers when `f` is `σ`-strongly convex (`σ > 0`). -/
theorem IsPrimalOpt.unique_of_strongConvexOn {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : IsPrimalOpt A b f x₁)
    (hx₂ : IsPrimalOpt A b f x₂) : x₁ = x₂ := by
  by_contra hne
  have hsc := hf.strictConvexOn hσ
  have hmid_feas : matrixCLM A ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = b := by
    rw [map_add, map_smul, map_smul, hx₁.1, hx₂.1, ← add_smul]
    norm_num
  have hlt := hsc.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : f x₁ = f x₂ := le_antisymm (hx₁.2 x₂ hx₂.1) (hx₂.2 x₁ hx₁.1)
  have hle := hx₁.2 _ hmid_feas
  simp only [smul_eq_mul, heq] at hlt
  linarith

/-- Existence and uniqueness of the primal solution of `min_{A x = b} f(x)` for any consistent
system and `σ`-strongly convex `f` (`σ > 0`). -/
theorem existsUnique_isPrimalOpt {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hcons : ∃ x₀, matrixCLM A x₀ = b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f) :
    ∃! xHat : EuclideanSpace ℝ (Fin n), IsPrimalOpt A b f xHat := by
  obtain ⟨hcont, -, -, -, -, -, hcoerc⟩ := strongConvexOn_fenchelConjugate_spec hσ hf
  obtain ⟨x₀, hx₀⟩ := hcons
  obtain ⟨B, hB⟩ := hcoerc (f x₀ + 1)
  let R : ℝ := max (‖x₀‖ + 1) B
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | matrixCLM A x = b} ∩ closedBall 0 R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 R).inter_left (isClosed_eq (matrixCLM A).continuous continuous_const)
  have hx₀_mem : x₀ ∈ K :=
    ⟨hx₀, mem_closedBall_zero_iff.mpr (by linarith [le_max_left (‖x₀‖ + 1) B])⟩
  obtain ⟨xHat, hxHat_K, hxHat_min⟩ := hK_comp.exists_isMinOn ⟨x₀, hx₀_mem⟩ hcont.continuousOn
  refine ⟨xHat, ⟨hxHat_K.1, fun z hz ↦ ?_⟩, fun x' hx' ↦ ?_⟩
  · by_cases hzR : ‖z‖ ≤ R
    · exact hxHat_min ⟨hz, mem_closedBall_zero_iff.mpr hzR⟩
    · have hBz : B ≤ ‖z‖ := (le_max_right (‖x₀‖ + 1) B).trans (le_of_not_ge hzR)
      have hx0_le : f xHat ≤ f x₀ := hxHat_min hx₀_mem
      linarith [hB z hBz]
  · exact hx'.unique_of_strongConvexOn hσ hf ⟨hxHat_K.1, fun z hz ↦ by
      by_cases hzR : ‖z‖ ≤ R
      · exact hxHat_min ⟨hz, mem_closedBall_zero_iff.mpr hzR⟩
      · have hBz : B ≤ ‖z‖ := (le_max_right (‖x₀‖ + 1) B).trans (le_of_not_ge hzR)
        have hx0_le : f xHat ≤ f x₀ := hxHat_min hx₀_mem
        linarith [hB z hBz]⟩

/-- Unique primal solution `x̂` of `min_{A x = b} f(x)`. -/
noncomputable def primalSol (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (IsPrimalOpt A b f)

/-- Defining formula for `Papers.arxiv_2310_17338.primalSol`. -/
theorem primalSol_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    primalSol A b f = Classical.epsilon (IsPrimalOpt A b f) :=
  rfl

/-- Characterization of `Papers.arxiv_2310_17338.primalSol` under consistency and strong
convexity. -/
theorem primalSol_spec {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hcons : ∃ x₀, matrixCLM A x₀ = b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f) :
    IsPrimalOpt A b f (primalSol A b f) := by
  obtain ⟨xHat, hxHat, _⟩ := existsUnique_isPrimalOpt hσ A b hcons hf
  exact Classical.epsilon_spec ⟨xHat, hxHat⟩

/-- Uniqueness equality for `Papers.arxiv_2310_17338.primalSol`. -/
theorem primalSol_eq_iff {σ : ℝ} (hσ : 0 < σ) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsPrimalOpt A b f x ↔ x = primalSol A b f :=
  ⟨fun hx ↦ hx.unique_of_strongConvexOn hσ hf (primalSol_spec hσ A b hcons hf),
    fun h ↦ h ▸ primalSol_spec hσ A b hcons hf⟩

/-- Unconstrained Fenchel dual objective `Ψ(y) = (f*(Aᵀ y)).toReal - ⟪b, y⟫_ℝ`. -/
noncomputable def dualObj (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  conjReal f ((matrixCLM A).adjoint y) - ⟪b, y⟫_ℝ

/-- Defining formula for `Papers.arxiv_2310_17338.dualObj`. -/
theorem dualObj_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    dualObj A b f y = conjReal f ((matrixCLM A).adjoint y) - ⟪b, y⟫_ℝ :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.dualObj`. -/
@[simp, grind =]
theorem dualObj_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    dualObj A b f y = conjReal f ((matrixCLM A).adjoint y) - ⟪b, y⟫_ℝ :=
  rfl

/-- Dual optimal value `Ψ̂ = inf_{y} Ψ(y)`. -/
noncomputable def dualOptVal (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (Set.range (dualObj A b f))

/-- Defining formula for `Papers.arxiv_2310_17338.dualOptVal`. -/
theorem dualOptVal_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    dualOptVal A b f = sInf (Set.range (dualObj A b f)) :=
  rfl

/-- Optimal solution set `Y* = argmin_{y} Ψ(y)` of the unconstrained dual problem. -/
def dualOptSet (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | IsMinOn (dualObj A b f) Set.univ y}

/-- Defining formula for `Papers.arxiv_2310_17338.dualOptSet`. -/
theorem dualOptSet_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    dualOptSet A b f = {y | IsMinOn (dualObj A b f) Set.univ y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2310_17338.dualOptSet`. -/
@[simp, grind =]
theorem mem_dualOptSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ dualOptSet A b f ↔ ∀ z : EuclideanSpace ℝ (Fin m), dualObj A b f y ≤ dualObj A b f z := by
  simp [dualOptSet_def, IsMinOn, IsMinFilter]

/-- Exact gradient `∇ Ψ(y) = A ∇ f*(Aᵀ y) - b` of the dual objective. -/
noncomputable def dualGrad (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  matrixCLM A (conjGrad f ((matrixCLM A).adjoint y)) - b

/-- Defining formula for `Papers.arxiv_2310_17338.dualGrad`. -/
theorem dualGrad_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    dualGrad A b f y = matrixCLM A (conjGrad f ((matrixCLM A).adjoint y)) - b :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.dualGrad`. -/
@[simp, grind =]
theorem dualGrad_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    dualGrad A b f y = matrixCLM A (conjGrad f ((matrixCLM A).adjoint y)) - b :=
  rfl

/-- Explicit Fréchet gradient of `dualObj A b f` when `f` is `σ`-strongly convex (`σ > 0`). -/
theorem hasFDerivAt_dualObj {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (dualObj A b f) (innerSL ℝ (dualGrad A b f y)) y := by
  have hgrad := (hasLipschitzGrad_conjReal hσ hf).hasFDerivAt ((matrixCLM A).adjoint y)
  have hcomp := hgrad.comp y (matrixCLM A).adjoint.hasFDerivAt
  have hsub := hcomp.sub ((innerSL ℝ b).hasFDerivAt (x := y))
  refine hsub.congr_fderiv ?_
  ext v
  simp only [dualGrad_apply, sub_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_sub_left]

/-- `HasGradientAt` form of `hasFDerivAt_dualObj`. -/
theorem hasGradientAt_dualObj {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (dualObj A b f) (dualGrad A b f y) y :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_dualObj hσ A b hf y)

/-- Global convexity of the dual objective `dualObj A b f` when `f` is `σ`-strongly convex. -/
theorem convexOn_dualObj {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) :
    ConvexOn ℝ Set.univ (dualObj A b f) := by
  have hconv := (strongConvexOn_fenchelConjugate_spec hσ hf).2.2.2.2.1
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [dualObj_apply, conjReal_apply, smul_eq_mul, map_add, map_smul, inner_add_right,
    real_inner_smul_right]
  have h1 := hconv.2 (Set.mem_univ ((matrixCLM A).adjoint x))
    (Set.mem_univ ((matrixCLM A).adjoint y)) ha hc hac
  simp only [smul_eq_mul] at h1
  linarith

/-- Global Lipschitz smoothness of `dualObj A b f` with constant `σ⁻¹ * ‖matrixCLM A‖ ^ 2`. -/
theorem hasLipschitzGrad_dualObj {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) :
    TauCeti.HasLipschitzGrad (σ⁻¹ * ‖matrixCLM A‖ ^ 2) (dualObj A b f) (dualGrad A b f) := by
  have hLip := hasLipschitzGrad_conjReal hσ hf
  refine ⟨mul_nonneg (inv_nonneg.mpr hσ.le) (sq_nonneg _), hasFDerivAt_dualObj hσ A b hf,
    fun y₁ y₂ ↦ ?_⟩
  simp only [dualGrad_apply, sub_sub_sub_cancel_right, ← map_sub]
  calc ‖matrixCLM A (conjGrad f ((matrixCLM A).adjoint y₁) -
        conjGrad f ((matrixCLM A).adjoint y₂))‖
      ≤ ‖matrixCLM A‖ * ‖conjGrad f ((matrixCLM A).adjoint y₁) -
          conjGrad f ((matrixCLM A).adjoint y₂)‖ := (matrixCLM A).le_opNorm _
    _ ≤ ‖matrixCLM A‖ * (σ⁻¹ * ‖(matrixCLM A).adjoint y₁ - (matrixCLM A).adjoint y₂‖) :=
        mul_le_mul_of_nonneg_left (hLip.lipschitz _ _) (norm_nonneg _)
    _ ≤ ‖matrixCLM A‖ * (σ⁻¹ * (‖(matrixCLM A).adjoint‖ * ‖y₁ - y₂‖)) := by
        rw [← map_sub]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((matrixCLM A).adjoint.le_opNorm _) (inv_nonneg.mpr hσ.le))
          (norm_nonneg _)
    _ = (σ⁻¹ * ‖matrixCLM A‖ ^ 2) * ‖y₁ - y₂‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- Specialization of `hasLipschitzGrad_dualObj` at `σ = 1` (`L_Ψ = ‖A‖₂²`). -/
theorem hasLipschitzGrad_dualObj_one (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ (1 : ℝ) f) :
    TauCeti.HasLipschitzGrad (‖matrixCLM A‖ ^ 2) (dualObj A b f) (dualGrad A b f) := by
  simpa using hasLipschitzGrad_dualObj zero_lt_one A b hf

/-- Blockwise Lipschitz smoothness of `dualObj A b f` with constants
`σ⁻¹ * blockLip A blockOf i`. -/
theorem hasBlockLipschitzGrad_dualObj {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (blockOf : Fin m → Fin M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) :
    Optimization.HasBlockLipschitzGrad (Optimization.partitionBlockU blockOf)
      (fun i ↦ σ⁻¹ * blockLip A blockOf i) (dualObj A b f) (dualGrad A b f) := by
  have hcomp := Optimization.HasBlockLipschitzGrad.comp_adjoint (hasLipschitzGrad_conjReal hσ hf)
    (Optimization.partitionBlockU blockOf) (matrixCLM A)
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hσ.le) (blockLip_nonneg A blockOf i),
    hasFDerivAt_dualObj hσ A b hf, fun i y h ↦ ?_⟩
  have hstep := hcomp.block_lipschitz i y h
  simp only [dualGrad_apply, map_sub, sub_sub_sub_cancel_right]
  simpa only [blockLip_def, blockMatrixCLM_def] using hstep

/-- Specialization of `hasBlockLipschitzGrad_dualObj` at `σ = 1`
(`L_i = ‖A_{(i)}‖₂²`). -/
theorem hasBlockLipschitzGrad_dualObj_one (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (blockOf : Fin m → Fin M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ (1 : ℝ) f) :
    Optimization.HasBlockLipschitzGrad (Optimization.partitionBlockU blockOf)
      (blockLip A blockOf) (dualObj A b f) (dualGrad A b f) := by
  simpa only [inv_one, one_mul] using hasBlockLipschitzGrad_dualObj zero_lt_one A b blockOf hf

/-- Dual invariance under `ker Aᵀ` translations whenever `b` lies in the range of `A`. -/
theorem dualObj_add_eq_of_mem_ker_adjoint {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hcons : ∃ x₀, matrixCLM A x₀ = b)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin m)} (hz : (matrixCLM A).adjoint z = 0) :
    dualObj A b f (y + z) = dualObj A b f y := by
  obtain ⟨x₀, rfl⟩ := hcons
  have hbz : ⟪matrixCLM A x₀, z⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_right]
  simp only [dualObj_apply, map_add, hz, add_zero, inner_add_right, hbz]

/-- Weak duality `-f x ≤ dualObj A b f y` for every primal feasible `x` and dual `y`. -/
theorem weakDuality_primalDual {σ : ℝ} (hσ : 0 < σ) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) {x : EuclideanSpace ℝ (Fin n)} (hx : matrixCLM A x = b)
    (y : EuclideanSpace ℝ (Fin m)) :
    -f x ≤ dualObj A b f y := by
  have htop := (strongConvexOn_fenchelConjugate_spec hσ hf).2.1
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (EReal.coe_ne_top (f x)) (htop ((matrixCLM A).adjoint y))
  simp only [EReal.toReal_coe, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    hx] at hfy
  rw [dualObj_apply, conjReal_apply]
  linarith

private lemma exists_dualOpt_on_orth {σ : ℝ} (hσ : 0 < σ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hcons : ∃ x₀, matrixCLM A x₀ = b)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ σ f) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
      (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ
    ∃ yHat ∈ V, ∀ y ∈ V, dualObj A b f yHat ≤ dualObj A b f y := by
  intro V
  have hxHat_spec := primalSol_spec hσ A b hcons hf
  by_cases hV : V = ⊥
  · refine ⟨0, V.zero_mem, fun y hy ↦ ?_⟩
    rw [hV, Submodule.mem_bot] at hy
    rw [hy]
  · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    let S : Set (EuclideanSpace ℝ (Fin m)) := (V : Set _) ∩ sphere 0 1
    have hS_ne : S.Nonempty := ⟨‖v₀‖⁻¹ • v₀, V.smul_mem _ hv₀_mem,
      by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]⟩
    have hS_comp : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).inter_left V.isClosed_of_finiteDimensional
    have hcont_adj :
        ContinuousOn (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖(matrixCLM A).adjoint y‖) S :=
      (continuous_norm.comp (matrixCLM A).adjoint.continuous).continuousOn
    obtain ⟨yS, hyS_mem, hyS_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_adj
    let c : ℝ := ‖(matrixCLM A).adjoint yS‖
    have hc_pos : 0 < c := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hy_ker : yS ∈ LinearMap.ker (matrixCLM A).adjoint.toLinearMap := h0
      have hy_orth : yS ∈ (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ := hyS_mem.1
      have hy0 : yS = 0 := inner_self_eq_zero.mp (hy_orth yS hy_ker)
      have h1 : ‖yS‖ = 1 := mem_sphere_zero_iff_norm.mp hyS_mem.2
      rw [hy0, norm_zero] at h1
      norm_num at h1
    have hlb : ∀ y ∈ V, c * ‖y‖ ≤ ‖(matrixCLM A).adjoint y‖ := fun y hy ↦ by
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hu_mem : (‖y‖⁻¹ • y) ∈ S := ⟨V.smul_mem _ hy,
          by simp [norm_smul, inv_mul_cancel₀ hy_pos.ne']⟩
        have hmin : c ≤ ‖(matrixCLM A).adjoint (‖y‖⁻¹ • y)‖ := hyS_min hu_mem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hmin
        rw [mul_comm]
        exact (le_inv_mul_iff₀ hy_pos).mp hmin
    obtain ⟨B, hB⟩ := tendsto_sub_inner_fenchelConjugate_atTop hσ hf (primalSol A b f)
      (dualObj A b f 0 + 1)
    let R : ℝ := max 1 (c⁻¹ * B)
    have hR_nn : 0 ≤ R := le_trans zero_le_one (le_max_left 1 _)
    let K : Set (EuclideanSpace ℝ (Fin m)) := (V : Set _) ∩ closedBall 0 R
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 R).inter_left V.isClosed_of_finiteDimensional
    have hcont_dual : Continuous (dualObj A b f) :=
      continuousOn_univ.mp ((convexOn_dualObj hσ A b hf).continuousOn isOpen_univ)
    obtain ⟨yHat, hyHat_K, hyHat_min⟩ :=
      hK_comp.exists_isMinOn
        ⟨(0 : EuclideanSpace ℝ (Fin m)), V.zero_mem,
          mem_closedBall_zero_iff.mpr (by simpa using hR_nn)⟩
        hcont_dual.continuousOn
    refine ⟨yHat, hyHat_K.1, fun y hy ↦ ?_⟩
    by_cases hyR : ‖y‖ ≤ R
    · exact hyHat_min ⟨hy, mem_closedBall_zero_iff.mpr hyR⟩
    · have hBy : B ≤ ‖(matrixCLM A).adjoint y‖ := by
        have hy_ge : c⁻¹ * B ≤ ‖y‖ := (le_max_right 1 (c⁻¹ * B)).trans (le_of_not_ge hyR)
        have hmul : B ≤ c * ‖y‖ := by
          have := mul_le_mul_of_nonneg_left hy_ge hc_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
        exact hmul.trans (hlb y hy)
      have hval := hB ((matrixCLM A).adjoint y) hBy
      have hinner : ⟪primalSol A b f, (matrixCLM A).adjoint y⟫_ℝ = ⟪b, y⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_right, hxHat_spec.1]
      rw [hinner, ← conjReal_apply] at hval
      have h0_le : dualObj A b f yHat ≤ dualObj A b f 0 :=
        hyHat_min ⟨V.zero_mem, mem_closedBall_zero_iff.mpr (by simpa using hR_nn)⟩
      simp only [dualObj_apply] at hval h0_le ⊢
      linarith

/-- Strong duality and primal-dual optimality system: for any consistent linear system `A x = b`
and `σ`-strongly convex `f` (`σ > 0`), the dual optimal set `dualOptSet A b f` is nonempty,
`dualOptVal A b f = -f (primalSol A b f)`, and any dual minimizer `yHat` recovers the unique primal
solution via `x̂ = ∇ f*(Aᵀ ŷ)` with `Aᵀ ŷ ∈ ∂f(x̂)`. -/
theorem exists_dualOpt_and_primalDual_eq {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) :
    let xHat := primalSol A b f
    (dualOptSet A b f).Nonempty ∧
      dualOptVal A b f = -f xHat ∧
      (∀ yHat : EuclideanSpace ℝ (Fin m),
        yHat ∈ dualOptSet A b f ↔ dualObj A b f yHat = -f xHat) ∧
      (∀ yHat ∈ dualOptSet A b f,
        xHat = conjGrad f ((matrixCLM A).adjoint yHat) ∧
          (matrixCLM A).adjoint yHat ∈ Optimization.hilbertSubdiff f xHat) := by
  intro xHat
  have hxHat_spec := primalSol_spec hσ A b hcons hf
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮ
  have hker_mem : ∀ z : EuclideanSpace ℝ (Fin m),
      z ∈ Vᗮ → (matrixCLM A).adjoint z = 0 := fun z hz ↦ by
    have hz' : z ∈ LinearMap.ker (matrixCLM A).adjoint.toLinearMap := by
      have h : z ∈ (LinearMap.ker (matrixCLM A).adjoint.toLinearMap)ᗮᗮ := hz
      rwa [Submodule.orthogonal_orthogonal] at h
    exact hz'
  have hproj_eq : ∀ y : EuclideanSpace ℝ (Fin m),
      dualObj A b f y = dualObj A b f (V.starProjection y) := fun y ↦ by
    have hdiff : y = V.starProjection y + (y - V.starProjection y) := by abel
    conv_lhs => rw [hdiff]
    exact dualObj_add_eq_of_mem_ker_adjoint hcons f _
      (hker_mem _ (Submodule.sub_starProjection_mem_orthogonal y))
  obtain ⟨yHat0, _, hyHat0⟩ := exists_dualOpt_on_orth hσ A b hcons hf
  have hyHat0_mem : yHat0 ∈ dualOptSet A b f := by
    rw [mem_dualOptSet_iff]
    intro z
    rw [hproj_eq z]
    exact hyHat0 (V.starProjection z) (Submodule.starProjection_apply_mem V z)
  have hstat : ∀ yHat ∈ dualOptSet A b f,
      xHat = conjGrad f ((matrixCLM A).adjoint yHat) ∧
        (matrixCLM A).adjoint yHat ∈ Optimization.hilbertSubdiff f xHat := by
    intro yHat hyHat
    have hloc : IsLocalMin (dualObj A b f) yHat :=
      Eventually.of_forall fun z ↦ (mem_dualOptSet_iff.mp hyHat) z
    have h0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_dualObj hσ A b hf yHat)
    have hsq : ‖dualGrad A b f yHat‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [innerSL_apply_apply, zero_apply] using
        DFunLike.congr_fun h0 (dualGrad A b f yHat)
    have hgrad0 : dualGrad A b f yHat = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let x' : EuclideanSpace ℝ (Fin n) := conjGrad f ((matrixCLM A).adjoint yHat)
    have hx'_feas : matrixCLM A x' = b := sub_eq_zero.mp hgrad0
    have hsub' : (matrixCLM A).adjoint yHat ∈ Optimization.hilbertSubdiff f x' :=
      conjGrad_mem_hilbertSubdiff hσ hf ((matrixCLM A).adjoint yHat)
    have hbg := subgradBregmanDiv_eq_fenchelConjugate hsub' (y := x')
    have hinner' : ⟪(matrixCLM A).adjoint yHat, x'⟫_ℝ = ⟪b, yHat⟫_ℝ := by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, hx'_feas]
    rw [Optimization.subgradBregmanDiv_self, hinner', ← conjReal_apply] at hbg
    have hval_eq : dualObj A b f yHat = -f x' := by
      rw [dualObj_apply]; linarith
    have hweak := weakDuality_primalDual hσ hf hxHat_spec.1 yHat
    have hfx_eq : f x' = f xHat :=
      le_antisymm (by linarith) (hxHat_spec.2 x' hx'_feas)
    have hx'_opt : IsPrimalOpt A b f x' :=
      ⟨hx'_feas, fun z hz ↦ hfx_eq.symm ▸ hxHat_spec.2 z hz⟩
    have hx'_eq : x' = xHat := hx'_opt.unique_of_strongConvexOn hσ hf hxHat_spec
    exact ⟨hx'_eq.symm, hx'_eq ▸ hsub'⟩
  have hval_at : ∀ yHat ∈ dualOptSet A b f, dualObj A b f yHat = -f xHat := fun yHat hyHat ↦ by
    obtain ⟨hx_eq, hsub⟩ := hstat yHat hyHat
    have hbg := subgradBregmanDiv_eq_fenchelConjugate hsub (y := xHat)
    have hinnerHat : ⟪(matrixCLM A).adjoint yHat, xHat⟫_ℝ = ⟪b, yHat⟫_ℝ := by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, hxHat_spec.1]
    rw [Optimization.subgradBregmanDiv_self, hinnerHat, ← conjReal_apply] at hbg
    rw [dualObj_apply]
    linarith
  have hopt_val : dualOptVal A b f = -f xHat := by
    rw [dualOptVal_def]
    refine le_antisymm ?_ ?_
    · rw [← hval_at yHat0 hyHat0_mem]
      refine csInf_le ⟨-f xHat, ?_⟩ ⟨yHat0, rfl⟩
      rintro _ ⟨y, rfl⟩
      exact weakDuality_primalDual hσ hf hxHat_spec.1 y
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      exact weakDuality_primalDual hσ hf hxHat_spec.1 y
  refine ⟨⟨yHat0, hyHat0_mem⟩, hopt_val, fun yHat ↦ ⟨hval_at yHat, fun heq ↦ ?_⟩, hstat⟩
  rw [mem_dualOptSet_iff]
  intro z
  rw [heq]
  exact weakDuality_primalDual hσ hf hxHat_spec.1 z

/-- Zero duality gap in the extended-real primal-dual formulation:
`f xHat + δ_{b}(A xHat) + Ψ(yHat) = 0`. -/
theorem primalDual_dualityGap_zero {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) {yHat : EuclideanSpace ℝ (Fin m)}
    (hyHat : yHat ∈ dualOptSet A b f) :
    ((f (primalSol A b f) : ℝ) : EReal) +
        MonotoneOperator.indicatorEReal ({b} : Set (EuclideanSpace ℝ (Fin m)))
          (matrixCLM A (primalSol A b f)) +
        ((dualObj A b f yHat : ℝ) : EReal) = 0 := by
  have hx := (primalSol_spec hσ A b hcons hf).1
  have hval := ((exists_dualOpt_and_primalDual_eq hσ A b hcons hf).2.2.1 yHat).mp hyHat
  have hind : MonotoneOperator.indicatorEReal ({b} : Set (EuclideanSpace ℝ (Fin m)))
      (matrixCLM A (primalSol A b f)) = 0 :=
    MonotoneOperator.indicatorEReal_of_mem (by simpa using hx)
  rw [hind, add_zero, hval, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

/-- Primal–dual Bregman distance identity: for consistent `A x = b`, `σ`-strongly convex `f`,
`xHat = primalSol A b f`, `d = Aᵀ y`, and `x = ∇ f*(d)`, the Bregman distance equals the dual
suboptimality gap: `D_f^d(x, x̂) = Ψ(y) - Ψ̂`. -/
theorem subgradBregmanDiv_eq_dualObj_sub {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ x₀, matrixCLM A x₀ = b) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (y : EuclideanSpace ℝ (Fin m)) :
    let d := (matrixCLM A).adjoint y
    let x := conjGrad f d
    let xHat := primalSol A b f
    d ∈ Optimization.hilbertSubdiff f x ∧
      Optimization.subgradBregmanDiv f d xHat x = dualObj A b f y - dualOptVal A b f := by
  intro d x xHat
  have hd_sub : d ∈ Optimization.hilbertSubdiff f x := conjGrad_mem_hilbertSubdiff hσ hf d
  have hbg := subgradBregmanDiv_eq_fenchelConjugate hd_sub (y := xHat)
  have hxHat_feas : matrixCLM A xHat = b := (primalSol_spec hσ A b hcons hf).1
  have hinner : ⟪d, xHat⟫_ℝ = ⟪b, y⟫_ℝ := by
    dsimp only [d]
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, hxHat_feas, real_inner_comm]
  have hopt_val : dualOptVal A b f = -f xHat :=
    (exists_dualOpt_and_primalDual_eq hσ A b hcons hf).2.1
  refine ⟨hd_sub, ?_⟩
  rw [hbg, hinner, hopt_val, dualObj_apply, conjReal_apply]
  ring

end ConjugateAndPrimalDual

section Algorithms

variable {m n M : ℕ}

/-- Dual block coordinate descent step for `BK`. -/
noncomputable def bkDualStep (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (i : Fin M)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Optimization.rbcdStep (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
    (dualGrad A b f) i y

/-- Defining formula for `Papers.arxiv_2310_17338.bkDualStep`. -/
theorem bkDualStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (i : Fin M)
    (y : EuclideanSpace ℝ (Fin m)) :
    bkDualStep A b f blockOf i y =
      y - (blockLip A blockOf i)⁻¹ • Optimization.partitionBlockU blockOf i
        ((Optimization.partitionBlockU blockOf i).adjoint (dualGrad A b f y)) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.bkDualStep`. -/
@[simp, grind =]
theorem bkDualStep_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (i : Fin M)
    (y : EuclideanSpace ℝ (Fin m)) :
    bkDualStep A b f blockOf i y =
      Optimization.rbcdStep (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
        (dualGrad A b f) i y :=
  rfl

/-- Dual iterate sequence `y^k` of the Block Bregman–Kaczmarz (`BK`) method. -/
noncomputable def bkDualIter (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  Optimization.rbcdIter (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
    (dualGrad A b f) y₀ ω k

/-- Defining formula for `Papers.arxiv_2310_17338.bkDualIter`. -/
theorem bkDualIter_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    bkDualIter A b f blockOf y₀ ω k =
      Optimization.rbcdIter (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
        (dualGrad A b f) y₀ ω k :=
  rfl

/-- Initial dual iterate `bkDualIter ... 0 = y₀`. -/
@[simp, grind =]
theorem bkDualIter_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) :
    bkDualIter A b f blockOf y₀ ω 0 = y₀ :=
  rfl

/-- Step recurrence for `bkDualIter`. -/
@[simp, grind =]
theorem bkDualIter_succ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    bkDualIter A b f blockOf y₀ ω (k + 1) =
      bkDualStep A b f blockOf (ω k) (bkDualIter A b f blockOf y₀ ω k) :=
  rfl

/-- Primal dual-slope step of `BK`:
`d ↦ d - ‖A_{(i)}‖₂⁻² A_{(i)}ᵀ (A_{(i)} ∇ f*(d) - b_{(i)})`. -/
noncomputable def bkPrimalStep (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (i : Fin M)
    (d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  d - (blockLip A blockOf i)⁻¹ • (blockMatrixCLM A blockOf i).adjoint
    (blockMatrixCLM A blockOf i (conjGrad f d) -
      (Optimization.partitionBlockU blockOf i).adjoint b)

/-- Defining formula for `Papers.arxiv_2310_17338.bkPrimalStep`. -/
theorem bkPrimalStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M) (i : Fin M)
    (d : EuclideanSpace ℝ (Fin n)) :
    bkPrimalStep A b f blockOf i d =
      d - (blockLip A blockOf i)⁻¹ • (blockMatrixCLM A blockOf i).adjoint
        (blockMatrixCLM A blockOf i (conjGrad f d) -
          (Optimization.partitionBlockU blockOf i).adjoint b) :=
  rfl

/-- Primal dual-slope trajectory `d^k` of the Block Bregman–Kaczmarz (`BK`) method. -/
noncomputable def bkPrimalD (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (d₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => d₀
  | k + 1 => bkPrimalStep A b f blockOf (ω k) (bkPrimalD A b f blockOf d₀ ω k)

/-- Initial `bkPrimalD ... 0 = d₀`. -/
@[simp, grind =]
theorem bkPrimalD_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (d₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) :
    bkPrimalD A b f blockOf d₀ ω 0 = d₀ :=
  rfl

/-- Recurrence for `bkPrimalD`. -/
@[simp, grind =]
theorem bkPrimalD_succ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (d₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) (k : ℕ) :
    bkPrimalD A b f blockOf d₀ ω (k + 1) =
      bkPrimalStep A b f blockOf (ω k) (bkPrimalD A b f blockOf d₀ ω k) :=
  rfl

/-- Primal iterate sequence `x^k = ∇ f*(d^k)` of the Block Bregman–Kaczmarz (`BK`) method. -/
noncomputable def bkPrimalX (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (d₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  conjGrad f (bkPrimalD A b f blockOf d₀ ω k)

/-- Defining formula for `Papers.arxiv_2310_17338.bkPrimalX`. -/
theorem bkPrimalX_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (d₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) (k : ℕ) :
    bkPrimalX A b f blockOf d₀ ω k = conjGrad f (bkPrimalD A b f blockOf d₀ ω k) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.bkPrimalX`. -/
@[simp, grind =]
theorem bkPrimalX_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (d₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) (k : ℕ) :
    bkPrimalX A b f blockOf d₀ ω k = conjGrad f (bkPrimalD A b f blockOf d₀ ω k) :=
  rfl

/-- Primal–dual equivalence for `BK`: starting from `d₀ = Aᵀ y₀` (e.g. `d₀ = 0` at `y₀ = 0`),
the primal updates satisfy `d^k = Aᵀ y^k` and `x^k = ∇ f*(Aᵀ y^k)` for all `k : ℕ`. -/
theorem bkPrimal_eq_dual (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    bkPrimalD A b f blockOf ((matrixCLM A).adjoint y₀) ω k =
        (matrixCLM A).adjoint (bkDualIter A b f blockOf y₀ ω k) ∧
      bkPrimalX A b f blockOf ((matrixCLM A).adjoint y₀) ω k =
        conjGrad f ((matrixCLM A).adjoint (bkDualIter A b f blockOf y₀ ω k)) := by
  have hd_eq : ∀ k : ℕ,
      bkPrimalD A b f blockOf ((matrixCLM A).adjoint y₀) ω k =
        (matrixCLM A).adjoint (bkDualIter A b f blockOf y₀ ω k) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [bkPrimalD_succ, bkDualIter_succ, ih, bkPrimalStep_def, bkDualStep_def]
      have hadj : (matrixCLM A).adjoint.comp (Optimization.partitionBlockU blockOf (ω k)) =
          (blockMatrixCLM A blockOf (ω k)).adjoint := by
        rw [blockMatrixCLM_def, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]
      have hinner_eq : (blockMatrixCLM A blockOf (ω k)).adjoint
            (blockMatrixCLM A blockOf (ω k)
                (conjGrad f ((matrixCLM A).adjoint (bkDualIter A b f blockOf y₀ ω k))) -
              (Optimization.partitionBlockU blockOf (ω k)).adjoint b) =
          (matrixCLM A).adjoint (Optimization.partitionBlockU blockOf (ω k)
            ((Optimization.partitionBlockU blockOf (ω k)).adjoint
              (dualGrad A b f (bkDualIter A b f blockOf y₀ ω k)))) := by
        rw [← hadj, ContinuousLinearMap.comp_apply, dualGrad_apply, blockMatrixCLM_def,
          ContinuousLinearMap.comp_apply,
          ← map_sub (Optimization.partitionBlockU blockOf (ω k)).adjoint]
      rw [hinner_eq, ← map_smul, ← map_sub]
  exact ⟨hd_eq k, by rw [bkPrimalX_apply, hd_eq k]⟩

/-- Dual iterate `y^k` of `ARBK` / `APPROX`. -/
noncomputable def arbkDualY (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  Optimization.approxY (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
    (dualGrad A b f) y₀ z₀ ω k

/-- Defining formula for `Papers.arxiv_2310_17338.arbkDualY`. -/
theorem arbkDualY_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkDualY A b f blockOf y₀ z₀ ω k =
      Optimization.approxY (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
        (dualGrad A b f) y₀ z₀ ω k :=
  rfl

/-- Initial value `arbkDualY ... 0 = y₀`. -/
@[simp, grind =]
theorem arbkDualY_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) :
    arbkDualY A b f blockOf y₀ z₀ ω 0 = y₀ :=
  rfl

/-- Auxiliary dual momentum iterate `z^k` of `ARBK`. -/
noncomputable def arbkDualZ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  Optimization.approxZ (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
    (dualGrad A b f) y₀ z₀ ω k

/-- Defining formula for `Papers.arxiv_2310_17338.arbkDualZ`. -/
theorem arbkDualZ_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkDualZ A b f blockOf y₀ z₀ ω k =
      Optimization.approxZ (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
        (dualGrad A b f) y₀ z₀ ω k :=
  rfl

/-- Initial value `arbkDualZ ... 0 = z₀`. -/
@[simp, grind =]
theorem arbkDualZ_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) :
    arbkDualZ A b f blockOf y₀ z₀ ω 0 = z₀ :=
  rfl

/-- Extrapolated dual iterate `v^k = (1 - θ_k) y^k + θ_k z^k` of `ARBK`. -/
noncomputable def arbkDualV (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  Optimization.approxV (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
    (dualGrad A b f) y₀ z₀ ω k

/-- Defining formula for `Papers.arxiv_2310_17338.arbkDualV`. -/
theorem arbkDualV_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkDualV A b f blockOf y₀ z₀ ω k =
      Optimization.approxV (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
        (dualGrad A b f) y₀ z₀ ω k :=
  rfl

/-- Primal dual-slope iterate `d^k = Aᵀ y^k` of `ARBK`. -/
noncomputable def arbkPrimalD (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (matrixCLM A).adjoint (arbkDualY A b f blockOf y₀ z₀ ω k)

/-- Defining formula for `Papers.arxiv_2310_17338.arbkPrimalD`. -/
theorem arbkPrimalD_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkPrimalD A b f blockOf y₀ z₀ ω k =
      (matrixCLM A).adjoint (arbkDualY A b f blockOf y₀ z₀ ω k) :=
  rfl

/-- Primal output sequence `x^k = ∇ f*(d^k)` of `ARBK`. -/
noncomputable def arbkPrimalX (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  conjGrad f (arbkPrimalD A b f blockOf y₀ z₀ ω k)

/-- Defining formula for `Papers.arxiv_2310_17338.arbkPrimalX`. -/
theorem arbkPrimalX_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkPrimalX A b f blockOf y₀ z₀ ω k = conjGrad f (arbkPrimalD A b f blockOf y₀ z₀ ω k) :=
  rfl

/-- Exact primal-dual coupling identity `x^k = ∇ f*(Aᵀ y^k)` for `ARBK`. -/
theorem arbkPrimal_eq_dual (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkPrimalD A b f blockOf y₀ z₀ ω k =
        (matrixCLM A).adjoint (arbkDualY A b f blockOf y₀ z₀ ω k) ∧
      arbkPrimalX A b f blockOf y₀ z₀ ω k =
        conjGrad f ((matrixCLM A).adjoint (arbkDualY A b f blockOf y₀ z₀ ω k)) :=
  ⟨rfl, rfl⟩

/-- Constant-`θ_k = M⁻¹` specialization of the `APPROX` / `ARBK` state recurrence. -/
noncomputable def arbkConstThetaIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) :
    ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  | 0 => (y₀, y₀)
  | k + 1 =>
    Optimization.approxStep (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
      (dualGrad A b f) ((M : ℝ)⁻¹) (ω k) (arbkConstThetaIter A b f blockOf y₀ ω k)

/-- Fixing `θ_k = θ₀ = M⁻¹` in `ARBK` recovers `BK` (`bkDualIter`) identically at every
iteration. -/
theorem arbk_const_theta_eq_bk [NeZero M] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (y₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkConstThetaIter A b f blockOf y₀ ω k =
      (bkDualIter A b f blockOf y₀ ω k, bkDualIter A b f blockOf y₀ ω k) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [arbkConstThetaIter, ih, bkDualIter_succ, bkDualStep_apply]
    have hstep : ∀ (i : Fin M) (y : EuclideanSpace ℝ (Fin m)),
        Optimization.approxStep (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
          (dualGrad A b f) ((M : ℝ)⁻¹) i (y, y) =
        (Optimization.rbcdStep (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
            (dualGrad A b f) i y,
          Optimization.rbcdStep (Optimization.partitionBlockU blockOf) (blockLip A blockOf)
            (dualGrad A b f) i y) := fun i y ↦ by
      rw [Optimization.approxStep_def]
      dsimp only
      have hv : (1 - (M : ℝ)⁻¹) • y + (M : ℝ)⁻¹ • y = y := by
        rw [← add_smul, sub_add_cancel, one_smul]
      have hM_mul : (M : ℝ) * (M : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hM
      rw [hv, hM_mul, one_mul, one_smul, sub_sub_cancel_left, ← sub_eq_add_neg]
      rfl
    exact hstep (ω k) (bkDualIter A b f blockOf y₀ ω k)

/-- Corrected primal-only `ARBK` step using the transpose block `A_{(i)}ᵀ = Aᵀ U_i`, updating
`(d, t) ∈ ℝ^n × ℝ^n` purely in primal slope space. -/
noncomputable def arbkPrimalOnlyStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (θ : ℝ) (i : Fin M)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let c := (1 - θ) • state.1 + θ • state.2
  let tNext := state.2 - ((M : ℝ) * θ * blockLip A blockOf i)⁻¹ •
    (blockMatrixCLM A blockOf i).adjoint
      (blockMatrixCLM A blockOf i (conjGrad f c) -
        (Optimization.partitionBlockU blockOf i).adjoint b)
  let dNext := c + ((M : ℝ) * θ) • (tNext - state.2)
  (dNext, tNext)

/-- Defining formula for `Papers.arxiv_2310_17338.arbkPrimalOnlyStep`. -/
theorem arbkPrimalOnlyStep_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (θ : ℝ) (i : Fin M)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    arbkPrimalOnlyStep A b f blockOf θ i state =
      let c := (1 - θ) • state.1 + θ • state.2
      let tNext := state.2 - ((M : ℝ) * θ * blockLip A blockOf i)⁻¹ •
        (blockMatrixCLM A blockOf i).adjoint
          (blockMatrixCLM A blockOf i (conjGrad f c) -
            (Optimization.partitionBlockU blockOf i).adjoint b)
      (c + ((M : ℝ) * θ) • (tNext - state.2), tNext) :=
  rfl

/-- Primal-only `ARBK` trajectory `(d^k, t^k) ∈ ℝ^n × ℝ^n` initialized at `d₀, t₀`. -/
noncomputable def arbkPrimalOnlyIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (d₀ t₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (d₀, t₀)
  | k + 1 =>
    arbkPrimalOnlyStep A b f blockOf (Optimization.tsengTheta (M : ℝ)⁻¹ k) (ω k)
      (arbkPrimalOnlyIter A b f blockOf d₀ t₀ ω k)

/-- Initial state `arbkPrimalOnlyIter ... 0 = (d₀, t₀)`. -/
@[simp, grind =]
theorem arbkPrimalOnlyIter_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (d₀ t₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) :
    arbkPrimalOnlyIter A b f blockOf d₀ t₀ ω 0 = (d₀, t₀) :=
  rfl

/-- Recurrence step for `arbkPrimalOnlyIter`. -/
@[simp, grind =]
theorem arbkPrimalOnlyIter_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (blockOf : Fin m → Fin M) (d₀ t₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkPrimalOnlyIter A b f blockOf d₀ t₀ ω (k + 1) =
      arbkPrimalOnlyStep A b f blockOf (Optimization.tsengTheta (M : ℝ)⁻¹ k) (ω k)
        (arbkPrimalOnlyIter A b f blockOf d₀ t₀ ω k) :=
  rfl

/-- Primal-only `ARBK` equivalence (with transpose block `A_{(i)}ᵀ = Aᵀ U_i`):
when `d₀ = Aᵀ y₀` and `t₀ = Aᵀ z₀`, the primal-only iterates satisfy
`d^k = Aᵀ y^k` and `t^k = Aᵀ z^k` for all `k`. -/
theorem arbkPrimalOnly_eq_dual (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (blockOf : Fin m → Fin M)
    (y₀ z₀ : EuclideanSpace ℝ (Fin m)) (ω : ℕ → Fin M) (k : ℕ) :
    arbkPrimalOnlyIter A b f blockOf ((matrixCLM A).adjoint y₀) ((matrixCLM A).adjoint z₀) ω k =
      ((matrixCLM A).adjoint (arbkDualY A b f blockOf y₀ z₀ ω k),
        (matrixCLM A).adjoint (arbkDualZ A b f blockOf y₀ z₀ ω k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [arbkPrimalOnlyIter_succ, ih]
    simp only [arbkDualY_def, arbkDualZ_def, Optimization.approxY_def, Optimization.approxZ_def,
      Optimization.approxIter_succ]
    set st := Optimization.approxIter (Optimization.partitionBlockU blockOf)
      (blockLip A blockOf) (dualGrad A b f) y₀ z₀ ω k
    set θ := Optimization.tsengTheta (M : ℝ)⁻¹ k
    set i := ω k
    have hadj : (matrixCLM A).adjoint.comp (Optimization.partitionBlockU blockOf i) =
        (blockMatrixCLM A blockOf i).adjoint := by
      rw [blockMatrixCLM_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have hc_eq : (1 - θ) • (matrixCLM A).adjoint st.1 + θ • (matrixCLM A).adjoint st.2 =
        (matrixCLM A).adjoint ((1 - θ) • st.1 + θ • st.2) := by
      rw [map_add, map_smul, map_smul]
    have hinner_eq : (blockMatrixCLM A blockOf i).adjoint
          (blockMatrixCLM A blockOf i
              (conjGrad f ((matrixCLM A).adjoint ((1 - θ) • st.1 + θ • st.2))) -
            (Optimization.partitionBlockU blockOf i).adjoint b) =
        (matrixCLM A).adjoint (Optimization.partitionBlockU blockOf i
          ((Optimization.partitionBlockU blockOf i).adjoint
            (dualGrad A b f ((1 - θ) • st.1 + θ • st.2)))) := by
      rw [← hadj, ContinuousLinearMap.comp_apply, dualGrad_apply, blockMatrixCLM_def,
        ContinuousLinearMap.comp_apply,
        ← map_sub (Optimization.partitionBlockU blockOf i).adjoint]
    have ht_eq : (matrixCLM A).adjoint st.2 -
        ((M : ℝ) * θ * blockLip A blockOf i)⁻¹ • (blockMatrixCLM A blockOf i).adjoint
          (blockMatrixCLM A blockOf i (conjGrad f ((1 - θ) • (matrixCLM A).adjoint st.1 +
              θ • (matrixCLM A).adjoint st.2)) -
            (Optimization.partitionBlockU blockOf i).adjoint b) =
        (matrixCLM A).adjoint (st.2 - ((M : ℝ) * θ * blockLip A blockOf i)⁻¹ •
          Optimization.partitionBlockU blockOf i ((Optimization.partitionBlockU blockOf i).adjoint
            (dualGrad A b f ((1 - θ) • st.1 + θ • st.2)))) := by
      rw [hc_eq, hinner_eq, ← map_smul, ← map_sub]
    rw [arbkPrimalOnlyStep_def, Optimization.approxStep_def]
    dsimp only
    rw [ht_eq, hc_eq]
    ext1
    · rw [← map_sub, ← map_smul, ← map_add]
    · rfl

end Algorithms

end Papers.arxiv_2310_17338
