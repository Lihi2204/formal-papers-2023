module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal R Karam, Bassam Bamieh, "Implicit
   Boundary Conditions in Partial Differential Equations Discretizations: Identifying Spurious
   Modes and Model Reduction", arXiv:2306.15802, https://arxiv.org/abs/2306.15802, DOI:
   https://doi.org/10.1016/j.jcp.2023.112743. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Finite-Dimensional Linear Differential-Algebraic Equations and Observability Reduction

This module formalizes the finite-dimensional linear differential-algebraic equation (DAE)
framework of Karam and Bamieh (`arXiv:2306.15802`, Section 2.1 and Appendix A):

$$\dot{z}(t) = A z(t), \qquad 0 = C z(t), \qquad t \ge 0,$$

where $A \in \mathbb{R}^{n \times n}$ and $C \in \mathbb{R}^{q \times n}$.

## Main declarations

- `Papers.arxiv_2306_15802.truncatedObsMatrix`,
  `Papers.arxiv_2306_15802.ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo`,
  `Papers.arxiv_2306_15802.ker_truncatedObsMatrix_anti`,
  `Papers.arxiv_2306_15802.ker_truncatedObsMatrix_eq_of_le`,
  `Papers.arxiv_2306_15802.ker_truncatedObsMatrix_card_isLargestInvariant`:
  the $k$-step truncated observability matrix $\mathcal{O}_k$, identification of its kernel with
  the finite-horizon unobservable subspace, monotonicity, Cayley--Hamilton stabilization at
  $k \ge n$, and maximality of $\ker(\mathcal{O}_n)$ among $A$-invariant subspaces of $\ker(C)$.
- `Papers.arxiv_2306_15802.IsDaeSolution`,
  `Papers.arxiv_2306_15802.hasDerivAt_exp_mulVec`,
  `Papers.arxiv_2306_15802.ode_solution_unique`,
  `Papers.arxiv_2306_15802.iteratedDeriv_exp_mulVec`,
  `Papers.arxiv_2306_15802.daeSolution_mul_pow_mulVec_eq_zero`,
  `Papers.arxiv_2306_15802.daeSolution_mul_pow_mulVec_eq_zero_of_nonneg`:
  continuous-time DAE trajectories, uniqueness via the matrix exponential, iterated derivatives
  $z^{(k)}(t) = A^k e^{tA} z_0$, and implicit algebraic constraints $C A^k z(t) = 0$.
- `Papers.arxiv_2306_15802.exists_daeSolution_iff_mem_ker_obsMatrix`,
  `Papers.arxiv_2306_15802.daeSolution_mem_ker_obsMatrix_of_nonneg`,
  `Papers.arxiv_2306_15802.daeSolution_eq_zero_of_rank_obsMatrix_eq`:
  solvability characterization $z_0 \in \ker(\mathcal{O}_n)$, forward invariance of
  $\ker(\mathcal{O}_n)$, and triviality of solutions when $\mathrm{rank}(\mathcal{O}_n) = n$.
- `Papers.arxiv_2306_15802.compressedOperator`,
  `Papers.arxiv_2306_15802.exists_observability_decomposition`,
  `Papers.arxiv_2306_15802.dae_constraintFree_transformation`,
  `Papers.arxiv_2306_15802.constraintFree_implies_daeSolution`:
  the observability block decomposition and equivalence between the constrained DAE and the
  unconstrained reduced ODE $\dot{y}(t) = (M^{-L} A M) y(t)$.

## Source correspondence

Corresponds to `JCP_revision_final.tex`, Section 2.1 (lines
205--379) and Appendix A (lines 1503--1633), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15802

open Matrix NormedSpace

/-! ### Truncated observability matrix and Cayley--Hamilton stabilization -/

section TruncatedObservability

/-- The $k$-step truncated observability matrix $\mathcal{O}_k$ stacking
$C, C A, \dots, C A^{k-1}$, with rows indexed by `Fin k × Fin q`. -/
@[expose] def truncatedObsMatrix {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) : Matrix (Fin k × Fin q) (Fin n) ℝ :=
  Matrix.of fun p j ↦ (C * A ^ (p.1 : ℕ)) p.2 j

/-- Definitional unfolding of `truncatedObsMatrix`. -/
theorem truncatedObsMatrix_def {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) :
    truncatedObsMatrix A C k = Matrix.of fun p j ↦ (C * A ^ (p.1 : ℕ)) p.2 j :=
  rfl

/-- Entrywise evaluation of `truncatedObsMatrix`. -/
@[simp, grind =]
theorem truncatedObsMatrix_apply {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (p : Fin k × Fin q) (j : Fin n) :
    truncatedObsMatrix A C k p j = (C * A ^ (p.1 : ℕ)) p.2 j :=
  rfl

/-- Block-row action of `truncatedObsMatrix` on a state vector `v`. -/
theorem truncatedObsMatrix_mulVec_apply {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (v : Fin n → ℝ) (p : Fin k × Fin q) :
    (truncatedObsMatrix A C k *ᵥ v) p = ((C * A ^ (p.1 : ℕ)) *ᵥ v) p.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- Reindexing the block-row horizon of `truncatedObsMatrix A C n` by
`finCongr (Fintype.card_fin n)` recovers `Matrix.observabilityMatrix A C`. -/
theorem truncatedObsMatrix_card_submatrix_eq_observabilityMatrix {n q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) :
    (truncatedObsMatrix A C n).submatrix
      (Equiv.prodCongr (finCongr (Fintype.card_fin n)) (Equiv.refl (Fin q))) id =
      Matrix.observabilityMatrix A C := by
  ext p j; simp

/-- The kernel of `truncatedObsMatrix A C k` equals `Matrix.unobservableSubmoduleUpTo A C k`. -/
theorem ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo {n q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) :
    LinearMap.ker (truncatedObsMatrix A C k).mulVecLin =
      Matrix.unobservableSubmoduleUpTo A C k := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mem_unobservableSubmoduleUpTo_iff]
  refine ⟨fun hv t ht ↦ ?_, fun hv ↦ ?_⟩
  · ext i; have hp := congrFun hv (⟨t, ht⟩, i); rwa [truncatedObsMatrix_mulVec_apply] at hp
  · ext p; rw [truncatedObsMatrix_mulVec_apply, hv p.1 p.1.isLt]; rfl

/-- The rank of `truncatedObsMatrix A C n` equals `Matrix.observabilityRank A C`. -/
theorem rank_truncatedObsMatrix_card_eq_observabilityRank {n q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) :
    (truncatedObsMatrix A C n).rank = Matrix.observabilityRank A C := by
  have hker : LinearMap.ker (truncatedObsMatrix A C n).mulVecLin =
      LinearMap.ker (Matrix.observabilityMatrix A C).mulVecLin := by
    rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo,
      ← Matrix.unobservableSubmodule_eq_ker_observabilityMatrix]
    simpa using Matrix.unobservableSubmoduleUpTo_card A C
  have h1 := (truncatedObsMatrix A C n).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (Matrix.observabilityMatrix A C).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.observabilityRank_eq_rank]
  change Module.finrank ℝ (LinearMap.range (truncatedObsMatrix A C n).mulVecLin) =
    Module.finrank ℝ (LinearMap.range (Matrix.observabilityMatrix A C).mulVecLin)
  rw [hker] at h1; omega

/-- Monotonicity of truncated observability kernels: `l ≤ k → ker O_k ≤ ker O_l`. -/
theorem ker_truncatedObsMatrix_anti {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) {l k : ℕ} (hlk : l ≤ k) :
    LinearMap.ker (truncatedObsMatrix A C k).mulVecLin ≤
      LinearMap.ker (truncatedObsMatrix A C l).mulVecLin := by
  rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo,
    ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo]
  exact Matrix.unobservableSubmoduleUpTo_anti A C hlk

/-- By the Cayley--Hamilton theorem, `ker O_k = ker O_n` for all `k ≥ n`. -/
theorem ker_truncatedObsMatrix_eq_of_le {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) {k : ℕ} (hnk : n ≤ k) :
    LinearMap.ker (truncatedObsMatrix A C k).mulVecLin =
      LinearMap.ker (truncatedObsMatrix A C n).mulVecLin := by
  have hcard : Matrix.unobservableSubmoduleUpTo A C n = Matrix.unobservableSubmodule A C := by
    simpa using Matrix.unobservableSubmoduleUpTo_card A C
  rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo,
    ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo,
    Matrix.unobservableSubmoduleUpTo_eq_of_card_le (by simpa using hnk), hcard]

/-- `ker O_n` is contained in `ker C`, is `A`-invariant, and contains every `A`-invariant
subspace contained in `ker C`. -/
theorem ker_truncatedObsMatrix_card_isLargestInvariant {n q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) :
    LinearMap.ker (truncatedObsMatrix A C n).mulVecLin ≤ LinearMap.ker C.mulVecLin ∧
    Submodule.map A.mulVecLin (LinearMap.ker (truncatedObsMatrix A C n).mulVecLin) ≤
      LinearMap.ker (truncatedObsMatrix A C n).mulVecLin ∧
    ∀ W : Submodule ℝ (Fin n → ℝ),
      W ≤ LinearMap.ker C.mulVecLin → Submodule.map A.mulVecLin W ≤ W →
        W ≤ LinearMap.ker (truncatedObsMatrix A C n).mulVecLin := by
  have hker : LinearMap.ker (truncatedObsMatrix A C n).mulVecLin =
      Matrix.unobservableSubmodule A C := by
    rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo]
    simpa using Matrix.unobservableSubmoduleUpTo_card A C
  rw [hker]
  refine ⟨fun x hx ↦ ?_, Matrix.map_mulVecLin_unobservableSubmodule_le A C, fun W hWC hWA x hx ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simpa using (Matrix.mem_unobservableSubmodule_iff.mp hx) 0
  · rw [Matrix.mem_unobservableSubmodule_iff]; intro k
    have hpow : (A ^ k) *ᵥ x ∈ W := by
      induction k with
      | zero => simpa using hx
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hWA ⟨_, ih, rfl⟩
    have hC := hWC hpow
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hC
    rwa [← Matrix.mulVec_mulVec]

end TruncatedObservability

/-! ### Continuous-time DAE trajectories and matrix exponential -/

section ContinuousDAE

/-- A trajectory `z : ℝ → Fin n → ℝ` is a continuous-time DAE solution for `(A, C)` if
`dz/dt = A z(t)` and `C z(t) = 0` for all `t ≥ 0`. -/
@[expose] def IsDaeSolution {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (z : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt z (A *ᵥ z t) t ∧ C *ᵥ z t = 0

/-- Definitional unfolding of `IsDaeSolution`. -/
theorem isDaeSolution_def {n q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (z : ℝ → Fin n → ℝ) :
    IsDaeSolution A C z = (∀ t : ℝ, 0 ≤ t → HasDerivAt z (A *ᵥ z t) t ∧ C *ᵥ z t = 0) :=
  rfl

/-- Characterization of `IsDaeSolution`. -/
@[simp, grind =]
theorem isDaeSolution_iff {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin q) (Fin n) ℝ} {z : ℝ → Fin n → ℝ} :
    IsDaeSolution A C z ↔ ∀ t : ℝ, 0 ≤ t → HasDerivAt z (A *ᵥ z t) t ∧ C *ᵥ z t = 0 :=
  Iff.rfl

private noncomputable def mulVecRightCLM {n : ℕ} (z₀ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ z₀
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ z₀
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M z₀ }

private noncomputable def mulVecLeftCLM {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap B.mulVecLin

private lemma hasDerivAt_fin_pi {k : ℕ} {f : ℝ → Fin k → ℝ} {f' : Fin k → ℝ} {t : ℝ}
    (h : ∀ i : Fin k, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  convert (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt
  ext x; simp

private lemma hasDerivAt_fin_apply {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : ι) :
    HasDerivAt (fun s ↦ f s i) (f' i) t := by
  have heq : ContinuousLinearMap.pi
      (fun j ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' j)) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f' := by ext x; simp
  have h1 : HasFDerivAt (fun s (j : ι) ↦ f s j)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' j)) t := by
    rw [heq]; exact hf
  simpa using (hasFDerivAt_pi.mp h1 i).hasDerivAt

private lemma hasDerivAt_matrix_apply {m n : ℕ} {f : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  have hi : HasDerivAt (fun s (b : Fin n) ↦ f s i b) (f' i) t :=
    hasDerivAt_fin_apply (f := fun s (a : Fin m) (b : Fin n) ↦ f s a b) (f' := f') hf i
  exact hasDerivAt_fin_apply (f := fun s (b : Fin n) ↦ f s i b) (f' := f' i) hi j

private lemma hasDerivAt_mulVecLeft {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ B *ᵥ f s) (B *ᵥ f') t := by
  refine hasDerivAt_fin_pi fun i ↦ ?_
  convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_fin_apply hf j).const_mul (B i j) using 1
  · ext s; simp [Matrix.mulVec, dotProduct]
  · rfl

private lemma hasDerivAt_mulVecRight {n : ℕ} (z₀ : Fin n → ℝ)
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s *ᵥ z₀) (f' *ᵥ z₀) t := by
  refine hasDerivAt_fin_pi fun i ↦ ?_
  convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_matrix_apply hf i j).mul_const (z₀ j) using 1
  · ext s; simp [Matrix.mulVec, dotProduct]
  · rfl

/-- Derivative of the matrix-exponential trajectory `s ↦ exp(s A) z₀`. -/
theorem hasDerivAt_exp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ z₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ z₀)) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hcomp := hasDerivAt_mulVecRight z₀ hexp
  rwa [← Matrix.mulVec_mulVec] at hcomp

/-- Uniqueness of solutions to `dw/dt = A w(t)` on `[0, ∞)`: `w(t) = exp(t A) w(0)`. -/
theorem ode_solution_unique {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : ℝ → Fin n → ℝ)
    (hw : ∀ t : ℝ, 0 ≤ t → HasDerivAt w (A *ᵥ w t) t) :
    ∀ t : ℝ, 0 ≤ t → w t = NormedSpace.exp (t • A) *ᵥ w 0 := by
  open scoped Matrix.Norms.Operator in
  intro t ht
  let g : ℝ → Fin n → ℝ := fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ w s
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g 0 s := by
    intro s hs
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have heq_neg : (-1 : ℝ) • (NormedSpace.exp ((t - s) • A) * A) =
        -(NormedSpace.exp ((t - s) • A) * A) := neg_one_smul ℝ _
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      rw [← heq_neg]
      exact (hasDerivAt_exp_smul_const A (t - s)).scomp s hsub
    have hw_s : HasDerivAt w (A *ᵥ w s) s := hw s hs.1
    refine hasDerivAt_fin_pi fun i ↦ ?_
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j : Fin n, NormedSpace.exp ((t - u) • A) i j * w u j)
        (∑ j : Fin n,
          ((-(NormedSpace.exp ((t - s) • A) * A)) i j * w s j +
            NormedSpace.exp ((t - s) • A) i j * (A *ᵥ w s) j)) s := by
      convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦
        (hasDerivAt_matrix_apply hexp i j).mul (hasDerivAt_fin_apply hw_s j) using 1
      ext u; simp [Finset.sum_apply, Pi.mul_apply]
    have hzero : (∑ j : Fin n,
        ((-(NormedSpace.exp ((t - s) • A) * A)) i j * w s j +
          NormedSpace.exp ((t - s) • A) i j * (A *ᵥ w s) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : Fin n, (-(NormedSpace.exp ((t - s) • A) * A)) i j * w s j) =
          -((NormedSpace.exp ((t - s) • A) * A) *ᵥ w s) i := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      have h2 : (∑ j : Fin n, NormedSpace.exp ((t - s) • A) i j * (A *ᵥ w s) j) =
          (NormedSpace.exp ((t - s) • A) *ᵥ (A *ᵥ w s)) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [h1, h2, Matrix.mulVec_mulVec, neg_add_cancel]
    rw [hzero] at hsum
    simpa [g, Matrix.mulVec, dotProduct] using hsum
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ 0) (C := 0)
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (convex_Icc (0 : ℝ) t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  simpa [g] using hnorm

/-- The `k`-th iterated derivative of `s ↦ exp(s A) z₀` equals `A^k exp(t A) z₀`. -/
theorem iteratedDeriv_exp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z₀ : Fin n → ℝ)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ z₀) t =
      (A ^ k) *ᵥ (NormedSpace.exp (t • A) *ᵥ z₀) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd := hasDerivAt_mulVecLeft (A ^ k) (hasDerivAt_exp_mulVec A z₀ t)
    rw [hd.deriv, Matrix.mulVec_mulVec, ← pow_succ]

/-- Every DAE solution satisfies the implicit algebraic constraints `(C A^k) z(0) = 0` for all
`k : ℕ`. -/
theorem daeSolution_mul_pow_mulVec_eq_zero {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin q) (Fin n) ℝ} {z : ℝ → Fin n → ℝ} (hz : IsDaeSolution A C z) (k : ℕ) :
    (C * A ^ k) *ᵥ z 0 = 0 := by
  have huniq := ode_solution_unique A z (fun t ht ↦ (hz t ht).1)
  let y : ℝ → Fin q → ℝ := fun s ↦ C *ᵥ (NormedSpace.exp (s • A) *ᵥ z 0)
  have hy_eq_zero : ∀ s ∈ Set.Ioi (0 : ℝ), y s = 0 := by
    intro s hs
    simp only [y, ← huniq s (le_of_lt hs)]
    exact (hz s (le_of_lt hs)).2
  have hy_iter : ∀ m : ℕ, ∀ s : ℝ,
      iteratedDeriv m y s = (C * A ^ m) *ᵥ (NormedSpace.exp (s • A) *ᵥ z 0) := by
    intro m
    induction m with
    | zero => intro s; simp [y, iteratedDeriv_zero]
    | succ m ihm =>
      intro s
      rw [iteratedDeriv_succ, funext ihm]
      have hd := hasDerivAt_mulVecLeft (C * A ^ m) (hasDerivAt_exp_mulVec A (z 0) s)
      rw [hd.deriv, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
  have hy_iter_zero : ∀ m : ℕ, ∀ s ∈ Set.Ioi (0 : ℝ), iteratedDeriv m y s = 0 := by
    intro m
    induction m with
    | zero => intro s hs; simpa [iteratedDeriv_zero] using hy_eq_zero s hs
    | succ m ihm =>
      intro s hs
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m y =ᶠ[nhds s] 0 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) ihm
      rw [hev.deriv_eq, Pi.zero_def, deriv_const]
  have hpos : ∀ s > (0 : ℝ), (C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ z 0) = 0 := fun s hs ↦ by
    rw [← hy_iter k s]; exact hy_iter_zero k s hs
  have hcont : Continuous (fun s : ℝ ↦ (C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ z 0)) := by
    open scoped Matrix.Norms.Operator in
    exact (mulVecLeftCLM (C * A ^ k)).continuous.comp
      ((mulVecRightCLM (z 0)).continuous.comp (differentiable_exp_smul_const ℝ A).continuous)
  have hev_lim :
      (fun s : ℝ ↦ (C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ z 0)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun _ ↦ (0 : Fin q → ℝ) :=
    eventually_mem_nhdsWithin.mono fun s hs ↦ hpos s hs
  have hlim : Filter.Tendsto (fun s : ℝ ↦ (C * A ^ k) *ᵥ (NormedSpace.exp (s • A) *ᵥ z 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.congr' hev_lim.symm
  simpa using tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

/-- Every DAE solution satisfies `(C A^k) z(t) = 0` for all `k : ℕ` and all `t ≥ 0`. -/
theorem daeSolution_mul_pow_mulVec_eq_zero_of_nonneg {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin q) (Fin n) ℝ} {z : ℝ → Fin n → ℝ} (hz : IsDaeSolution A C z)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (C * A ^ k) *ᵥ z t = 0 := by
  let z' : ℝ → Fin n → ℝ := fun s ↦ z (t + s)
  have hz' : IsDaeSolution A C z' := fun s hs ↦ by
    have hts : 0 ≤ t + s := add_nonneg ht hs
    have hadd : HasDerivAt (fun u : ℝ ↦ t + u) 1 s := by simpa using (hasDerivAt_id s).const_add t
    have hcomp : HasDerivAt (fun u : ℝ ↦ z (t + u)) ((1 : ℝ) • (A *ᵥ z (t + s))) s :=
      HasDerivAt.scomp s (hz (t + s) hts).1 hadd
    exact ⟨by simpa [z'] using hcomp, (hz (t + s) hts).2⟩
  simpa [z'] using daeSolution_mul_pow_mulVec_eq_zero hz' k

end ContinuousDAE

/-! ### Solvability and forward invariance of the unobservable subspace -/

section DAESolvability

/-- A continuous-time DAE solution with initial condition `z(0) = z₀` exists if and only if
`z₀ ∈ ker O_n`. -/
theorem exists_daeSolution_iff_mem_ker_obsMatrix {n q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) (z₀ : Fin n → ℝ) :
    (∃ z : ℝ → Fin n → ℝ, IsDaeSolution A C z ∧ z 0 = z₀) ↔
      z₀ ∈ LinearMap.ker (truncatedObsMatrix A C n).mulVecLin := by
  have hcard : Matrix.unobservableSubmoduleUpTo A C n = Matrix.unobservableSubmodule A C := by
    simpa using Matrix.unobservableSubmoduleUpTo_card A C
  rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo, hcard,
    Matrix.mem_unobservableSubmodule_iff]
  refine ⟨fun ⟨z, hz, h0⟩ k ↦ h0 ▸ daeSolution_mul_pow_mulVec_eq_zero hz k, fun hz₀ ↦ ?_⟩
  refine ⟨fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ z₀, fun t _ ↦ ?_, by simp⟩
  refine ⟨hasDerivAt_exp_mulVec A z₀ t, ?_⟩
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin q → ℝ) :=
    (mulVecLeftCLM C).comp (mulVecRightCLM z₀)
  have hhas : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (t • A) ^ k)
      (NormedSpace.exp (t • A)) :=
    NormedSpace.exp_series_hasSum_exp' (t • A)
  have hhasL := hhas.map L L.continuous
  have hterm : ∀ k : ℕ, L ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) = 0 := fun k ↦ by
    have hpow : (t • A) ^ k = (t ^ k) • (A ^ k) := smul_pow t A k
    change C *ᵥ (((k.factorial : ℝ)⁻¹ • (t • A) ^ k) *ᵥ z₀) = 0
    rw [hpow, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hz₀ k, smul_zero, smul_zero]
  have hzero_sum : HasSum (0 : ℕ → Fin q → ℝ) (L (NormedSpace.exp (t • A))) := by
    convert hhasL using 1
    ext k i
    exact congrFun (hterm k).symm i
  exact hzero_sum.unique hasSum_zero

/-- Every DAE solution remains inside `ker O_n` for all `t ≥ 0`. -/
theorem daeSolution_mem_ker_obsMatrix_of_nonneg {n q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin q) (Fin n) ℝ} {z : ℝ → Fin n → ℝ}
    (hz : IsDaeSolution A C z) {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ LinearMap.ker (truncatedObsMatrix A C n).mulVecLin := by
  rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo, Matrix.mem_unobservableSubmoduleUpTo_iff]
  exact fun k _ ↦ daeSolution_mul_pow_mulVec_eq_zero_of_nonneg hz k ht

/-- If `O_n` has full column rank `n`, then every DAE solution is identically zero on `[0, ∞)`. -/
theorem daeSolution_eq_zero_of_rank_obsMatrix_eq {n q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin q) (Fin n) ℝ}
    (hrank : (truncatedObsMatrix A C n).rank = n)
    {z : ℝ → Fin n → ℝ} (hz : IsDaeSolution A C z) :
    ∀ t : ℝ, 0 ≤ t → z t = 0 := by
  have hobs : Matrix.observabilityRank A C = Fintype.card (Fin n) := by
    rw [← rank_truncatedObsMatrix_card_eq_observabilityRank, hrank, Fintype.card_fin]
  have hcard : Matrix.unobservableSubmoduleUpTo A C n = Matrix.unobservableSubmodule A C := by
    simpa using Matrix.unobservableSubmoduleUpTo_card A C
  have hbot : LinearMap.ker (truncatedObsMatrix A C n).mulVecLin = ⊥ := by
    rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo, hcard]
    exact (Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot A C).mp hobs
  intro t ht
  have hmem := daeSolution_mem_ker_obsMatrix_of_nonneg hz ht
  rwa [hbot, Submodule.mem_bot] at hmem

end DAESolvability

/-! ### Observability decomposition and constraint-free transformation -/

section ConstraintFreeReduction

/-- The compressed operator `A_r = M_L * A * M` on `ℝ^r` associated with a basis matrix `M` of
`ker O_n` and a left inverse `M_L` of `M`. -/
@[expose] def compressedOperator {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  M_L * A * M

/-- Definitional unfolding of `compressedOperator`. -/
theorem compressedOperator_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ) :
    compressedOperator A M M_L = M_L * A * M :=
  rfl

/-- Observability decomposition for `(A, C)` relative to a full-column-rank basis `M` of `ker O_n`
and a left inverse `M_L`: there exist complementary matrices `N` and `Y` of size `n × (n - r)`
satisfying `Nᵀ * M = 0`, mutual inverses `[Nᵀ; M_L]` and `[Y M]`, `Nᵀ * A * M = 0`, and
`C * M = 0`. -/
theorem exists_observability_decomposition {n q r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ)
    (hM_inj : Function.Injective M.mulVec)
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C n).mulVecLin)
    (hML : M_L * M = 1) :
    ∃ (N : Matrix (Fin n) (Fin (n - r)) ℝ) (Y : Matrix (Fin n) (Fin (n - r)) ℝ),
      Nᵀ * M = 0 ∧
      Matrix.fromRows Nᵀ M_L * Matrix.fromCols Y M = 1 ∧
      Matrix.fromCols Y M * Matrix.fromRows Nᵀ M_L = 1 ∧
      Nᵀ * A * M = 0 ∧
      C * M = 0 := by
  have hM_lin_inj : Function.Injective M.mulVecLin := hM_inj
  have hr_le : r ≤ n := by
    have hfin := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [LinearMap.finrank_range_of_inj hM_lin_inj] at hfin
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hfin
  let K_Mt : Submodule ℝ (Fin n → ℝ) := LinearMap.ker Mᵀ.mulVecLin
  have hKdim : Module.finrank ℝ K_Mt = n - r := by
    have hrk : Mᵀ.rank = r := by
      rw [Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hM_lin_inj,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hsum := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
    change Mᵀ.rank + Module.finrank ℝ K_Mt = Module.finrank ℝ (Fin n → ℝ) at hsum
    rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum; omega
  let bN : Module.Basis (Fin (n - r)) ℝ K_Mt := (Module.finBasis ℝ K_Mt).reindex (finCongr hKdim)
  let N : Matrix (Fin n) (Fin (n - r)) ℝ := Matrix.of fun i j ↦ (bN j : Fin n → ℝ) i
  have hNM : Nᵀ * M = 0 := by
    ext j k
    have hmem := (bN j).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    simpa [N, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmem k
  have hN_inj : Function.Injective N.mulVec := by
    intro u₁ u₂ hu
    have hu0 : N *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
    have hsum : ∑ j : Fin (n - r), (u₁ - u₂) j • bN j = 0 := by
      ext i
      simpa [N, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hu0 i
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bN.linearIndependent (u₁ - u₂) hsum j)
  let e : Fin n ≃ Fin (n - r) ⊕ Fin r := (Matrix.kalmanBlockEquiv hr_le).symm
  let L_mat : Matrix (Fin (n - r) ⊕ Fin r) (Fin n) ℝ := Matrix.fromRows Nᵀ M_L
  have hL_vecMul_inj : Function.Injective L_mat.vecMul := by
    intro w₁ w₂ hw
    dsimp only at hw
    have hw0 : (w₁ - w₂) ᵥ* L_mat = 0 := by rw [Matrix.sub_vecMul, hw, sub_self]
    change (w₁ - w₂) ᵥ* Matrix.fromRows Nᵀ M_L = 0 at hw0
    rw [Matrix.vecMul_fromRows] at hw0
    have hwM := congrArg (fun v ↦ v ᵥ* M) hw0
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hNM, hML,
      Matrix.vecMul_zero, Matrix.vecMul_one, Matrix.zero_vecMul, zero_add] at hwM
    rw [hwM, Matrix.zero_vecMul, add_zero] at hw0
    have hw1 : (w₁ - w₂) ∘ Sum.inl = 0 := by
      apply hN_inj; rw [← Matrix.transpose_transpose N, Matrix.mulVec_transpose, Matrix.mulVec_zero]
      exact hw0
    ext (i | j)
    · exact sub_eq_zero.mp (congrFun hw1 i)
    · exact sub_eq_zero.mp (congrFun hwM j)
  let L_sq : Matrix (Fin n) (Fin n) ℝ := L_mat.submatrix e id
  have hLsq_vecMul_inj : Function.Injective L_sq.vecMul := by
    intro w₁ w₂ h
    have h' : (w₁ ∘ e.symm) ᵥ* L_mat = (w₂ ∘ e.symm) ᵥ* L_mat := by
      ext k; simpa [L_sq, Matrix.vecMul, dotProduct, ← Equiv.sum_comp e] using congrFun h k
    ext i; simpa using congrFun (hL_vecMul_inj h') (e i)
  have hLsq_mulVec_inj : Function.Injective L_sq.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.rank_transpose,
      Matrix.rank_eq_card_iff_mulVec_injective]
    intro w₁ w₂ h; apply hLsq_vecMul_inj
    change w₁ ᵥ* L_sq = w₂ ᵥ* L_sq; rwa [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]
  have hLsq_surj : Function.Surjective L_sq.mulVec := by
    have hsurj : Function.Surjective L_sq.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hLsq_mulVec_inj
    exact hsurj
  choose col hcol using hLsq_surj
  let R_sq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ col (Pi.single j 1) i
  have hLR_sq : L_sq * R_sq = 1 := by
    ext i j
    have hij := congrFun (hcol (Pi.single j 1)) i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      R_sq, Matrix.of_apply] at hij ⊢
    simpa [eq_comm] using hij
  have hRL_sq : R_sq * L_sq = 1 := (mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hLR_sq
  let R_mat : Matrix (Fin n) (Fin (n - r) ⊕ Fin r) ℝ := R_sq.submatrix id e.symm
  have hLR_raw : L_mat * R_mat = 1 := by
    ext a b
    have hcalc : (L_mat * R_mat) a b = (L_sq * R_sq) (e.symm a) (e.symm b) := by
      simp [L_sq, R_mat, Matrix.mul_apply]
    rw [hcalc, hLR_sq, Matrix.one_apply, Matrix.one_apply]; simp
  have hRL_raw : R_mat * L_mat = 1 := by
    ext i j
    have hcalc : (R_mat * L_mat) i j = (R_sq * L_sq) i j := by
      simp [L_sq, R_mat, Matrix.mul_apply, ← Equiv.sum_comp e]
    rw [hcalc, hRL_sq]
  let Y : Matrix (Fin n) (Fin (n - r)) ℝ := R_mat.toCols₁
  let M' : Matrix (Fin n) (Fin r) ℝ := R_mat.toCols₂
  have hR_cols : R_mat = Matrix.fromCols Y M' := (Matrix.fromCols_toCols R_mat).symm
  have hblocks : Matrix.fromBlocks (Nᵀ * Y) (Nᵀ * M') (M_L * Y) (M_L * M') = 1 := by
    rw [← Matrix.fromRows_mul_fromCols]; simpa [L_mat, hR_cols] using hLR_raw
  have hNM' : Nᵀ * M' = 0 := by
    ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hblocks (Sum.inl i)) (Sum.inr j)
  have hMLM' : M_L * M' = 1 := by
    ext i j; simpa [Matrix.one_apply] using congrFun (congrFun hblocks (Sum.inr i)) (Sum.inr j)
  have hM'M : M' = M := by
    have hdiff : L_mat * (M' - M) = 0 := by
      simp [L_mat, Matrix.mul_sub, hNM', hNM, hMLM', hML]
    have hmul := congrArg (fun X ↦ R_mat * X) hdiff
    rwa [← Matrix.mul_assoc, hRL_raw, Matrix.one_mul, Matrix.mul_zero, sub_eq_zero] at hmul
  have hR_eq : R_mat = Matrix.fromCols Y M := by rw [hR_cols, hM'M]
  obtain ⟨hCKer, hAInv, _⟩ := ker_truncatedObsMatrix_card_isLargestInvariant A C
  have hcol_mem (j : Fin r) : M *ᵥ Pi.single j (1 : ℝ) ∈
      LinearMap.ker (truncatedObsMatrix A C n).mulVecLin := hM_range ▸ ⟨Pi.single j 1, rfl⟩
  have hCM : C * M = 0 := by
    ext i j
    have h0 := hCKer (hcol_mem j)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at h0
    simpa [Matrix.mulVec_single] using congrFun h0 i
  have hNAM : Nᵀ * A * M = 0 := by
    ext i j
    have hAcol : A *ᵥ (M *ᵥ Pi.single j (1 : ℝ)) ∈
        LinearMap.ker (truncatedObsMatrix A C n).mulVecLin :=
      hAInv ⟨M *ᵥ Pi.single j 1, hcol_mem j, rfl⟩
    rw [← hM_range] at hAcol
    rcases hAcol with ⟨u, hu⟩
    have hcalc : (Nᵀ * A * M) *ᵥ Pi.single j (1 : ℝ) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hu,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hNM, Matrix.zero_mulVec]
    simpa [Matrix.mulVec_single] using congrFun hcalc i
  exact ⟨N, Y, hNM, by simpa [L_mat, hR_eq] using hLR_raw,
    by simpa [L_mat, hR_eq] using hRL_raw, hNAM, hCM⟩

/-- Forward direction of the constraint-free DAE transformation: every solution `z` of the DAE
has the form `z(t) = M y(t)`, where `y(t) = M_L z(t)` solves the unconstrained ODE
`dy/dt = (M_L A M) y(t)`. -/
theorem dae_constraintFree_transformation {n q r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin q) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin r) ℝ} {M_L : Matrix (Fin r) (Fin n) ℝ}
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C n).mulVecLin)
    (hML : M_L * M = 1)
    {z : ℝ → Fin n → ℝ} (hz : IsDaeSolution A C z) :
    let y : ℝ → Fin r → ℝ := fun t ↦ M_L *ᵥ z t
    (∀ t : ℝ, 0 ≤ t → HasDerivAt y (compressedOperator A M M_L *ᵥ y t) t) ∧
    (∀ t : ℝ, 0 ≤ t → z t = M *ᵥ y t) := by
  intro y
  have hz_eq : ∀ t : ℝ, 0 ≤ t → z t = M *ᵥ y t := by
    intro t ht
    have hmem := daeSolution_mem_ker_obsMatrix_of_nonneg hz ht
    rw [← hM_range] at hmem
    rcases hmem with ⟨u, hu⟩
    change M *ᵥ u = z t at hu
    have hyu : y t = u := by simp only [y, ← hu, Matrix.mulVec_mulVec, hML, Matrix.one_mulVec]
    rw [hyu, hu]
  refine ⟨fun t ht ↦ ?_, hz_eq⟩
  have hd := hasDerivAt_mulVecLeft M_L (hz t ht).1
  have hvec : M_L *ᵥ (A *ᵥ z t) = compressedOperator A M M_L *ᵥ y t := by
    conv_lhs => rw [hz_eq t ht]
    simp only [compressedOperator, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rwa [hvec] at hd

/-- Converse of the constraint-free DAE transformation: if `y` solves the unconstrained reduced
ODE `dy/dt = (M_L A M) y(t)` for `t ≥ 0`, then `z(t) = M y(t)` solves the constrained DAE. -/
theorem constraintFree_implies_daeSolution {n q r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin q) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin r) ℝ} {M_L : Matrix (Fin r) (Fin n) ℝ}
    (hM_inj : Function.Injective M.mulVec)
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C n).mulVecLin)
    (hML : M_L * M = 1)
    {y : ℝ → Fin r → ℝ}
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (compressedOperator A M M_L *ᵥ y t) t) :
    IsDaeSolution A C (fun t ↦ M *ᵥ y t) := by
  obtain ⟨N, Y, _, _, hRL, hNAM, hCM⟩ :=
    exists_observability_decomposition A C M M_L hM_inj hM_range hML
  rw [Matrix.fromCols_mul_fromRows] at hRL
  intro t ht
  refine ⟨?_, ?_⟩
  · have hd := hasDerivAt_mulVecLeft M (hy t ht)
    have hvec : M *ᵥ (compressedOperator A M M_L *ᵥ y t) = A *ᵥ (M *ᵥ y t) := by
      have hterm1 : (Y * Nᵀ) *ᵥ (A *ᵥ (M *ᵥ y t)) = 0 := by
        rw [← Matrix.mulVec_mulVec (A *ᵥ (M *ᵥ y t)) Y Nᵀ,
          Matrix.mulVec_mulVec (M *ᵥ y t) Nᵀ A,
          Matrix.mulVec_mulVec (y t) (Nᵀ * A) M, hNAM, Matrix.zero_mulVec, Matrix.mulVec_zero]
      have hterm2 : (M * M_L) *ᵥ (A *ᵥ (M *ᵥ y t)) =
          M *ᵥ (compressedOperator A M M_L *ᵥ y t) := by
        simp only [compressedOperator, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hid := congrArg (fun X ↦ X *ᵥ (A *ᵥ (M *ᵥ y t))) hRL
      rw [Matrix.one_mulVec, Matrix.add_mulVec, hterm1, zero_add, hterm2] at hid
      exact hid
    rwa [hvec] at hd
  · rw [Matrix.mulVec_mulVec, hCM, Matrix.zero_mulVec]

end ConstraintFreeReduction

end Papers.arxiv_2306_15802
