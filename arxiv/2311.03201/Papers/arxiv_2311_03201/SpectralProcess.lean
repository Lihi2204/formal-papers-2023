module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.PositiveDefinite.MercerTrace
import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spatial Process Hilbert Space, Karhunen–Loève Spectrum, and Discrete Principal Components

This module establishes the foundational mathematical structures and spectral decompositions for
centered second-order spatial processes $Y(s)$ ($s \in D \subset \mathbb{R}^d$) with continuous
covariance kernel $K(s, x) = E[Y(s)Y(x)]$ in `arXiv:2311.03201v1` (Sections 2 and 4):

1. **Centered spatial process and generated Hilbert space (`CenteredSpatialProcess`,
   `processHilbertSpace`, `sampleSubspace`, `predictiveProcess`)**: models a mean-zero
   $L^2(\Omega, \mathbb{P})$ stochastic process on a compact subset $D \subset \mathbb{R}^d$ with
   positive Lebesgue measure and continuous positive-diagonal covariance kernel $K \in C(D \times D,
   \mathbb{R})$, together with the closed generated Hilbert subspace $H \le L^2(\mathbb{P})$, the
   finite-sample subspace $H_n = \mathrm{span}\{Y(s_1), \dots, Y(s_n)\}$, and the predictive
   process $Y_n^*(s) = \Pi[Y(s) \mid H_n]$.
2. **Discrete Karhunen–Loève decomposition (`sampleCovMatrix`, `sampleEigenvalues`,
   `sampleEigenvector`, `principalComponent`)**: real symmetric positive-semidefinite sample
   covariance matrix $V_n = (K(s_i, s_j))_{i,j=1}^n$, decreasing eigenvalues $\lambda_{n,i}$,
   orthonormal eigenvectors $\mathbf{u}_i$, orthogonal principal components $Z_i = \mathbf{u}_i^\top
   \mathbf{Y}$ with $\mathrm{Var}(Z_i) = \lambda_{n,i}$, and the discrete KL expansion
   $Y(s_j) = \sum_{i=1}^n u_{i,j} Z_i$ (Equations (5)–(6) of `arXiv:2311.03201v1`).
3. **Continuous Karhunen–Loève spectrum and analysis operator (`domainMeasure`, `kernelIntegralOp`,
   `klEigenvalue`, `analysisOp`)**: Hilbert–Schmidt integral operator $T_K$ on $L^2(D)$,
   nonincreasing KL eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge 0$, and the bounded linear
   analysis operator $S : H \to L^2(D)$ satisfying $S \circ S^* = T_K$.

## Main declarations

* `CenteredSpatialProcess`, `CenteredSpatialProcess.processHilbertSpace`,
  `CenteredSpatialProcess.sampleSubspace`, `CenteredSpatialProcess.predictiveProcess`:
  centered second-order spatial process and closed/finite-sample projection subspaces.
* `CenteredSpatialProcess.sampleCovMatrix`, `CenteredSpatialProcess.sampleEigenvalues`,
  `CenteredSpatialProcess.sampleEigenvector`, `CenteredSpatialProcess.principalComponent`,
  `CenteredSpatialProcess.sample_eq_sum_principalComponent`,
  `CenteredSpatialProcess.discrete_kl_expansion`: sample covariance matrix, ordered eigenvalues,
  and discrete Karhunen–Loève expansion.
* `CenteredSpatialProcess.domainMeasure`, `CenteredSpatialProcess.kernelIntegralOp`,
  `CenteredSpatialProcess.klEigenvalue`, `CenteredSpatialProcess.analysisOp`:
  continuous KL eigenvalues and analysis operator.

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 2, Equations (`\label{KL}`, `\label{KL-K}`, `\label{eqn:Y-decom}`, `\label{KL-disc}`):
  `klEigenvalue`, `sample_eq_sum_principalComponent`, `discrete_kl_expansion`.
* Section 4, predictive process (`\label{Optim-B}`): `predictiveProcess`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

/-! ### 1. Centered Second-Order Spatial Process and Subspaces -/

section ProcessSetup

/-- A centered second-order spatial stochastic process $Y(s)$ indexed by $s \in \mathbb{R}^d$
over a compact spatial domain $D \subset \mathbb{R}^d$ with positive Lebesgue volume and continuous
covariance kernel $K \in C(D \times D, \mathbb{R})$ satisfying $K(s, x) = E[Y(s)Y(x)]$ and
$K(s, s) > 0$ on $D$. -/
structure CenteredSpatialProcess (d : ℕ) (Ω : Type*) [MeasureSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] where
  /-- Compact spatial observation region $D \subset \mathbb{R}^d$. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Compactness of $D$. -/
  isCompact_domain : IsCompact domain
  /-- Strict positivity of the Lebesgue measure $|D| > 0$. -/
  volume_real_domain_pos : 0 < volume.real domain
  /-- Square-integrable random field $Y(s) \in L^2(\Omega, P)$. -/
  field : EuclideanSpace ℝ (Fin d) → Lp ℝ 2 P
  /-- Mean-zero property $E[Y(s)] = 0$ for every $s \in D$. -/
  mean_zero : ∀ s ∈ domain, ∫ ω, field s ω ∂P = 0
  /-- Continuous covariance function $K(s, x)$ on $D \times D$. -/
  covKernel : C(domain × domain, ℝ)
  /-- Covariance identity $E[Y(s)Y(x)] = \langle Y(s), Y(x) \rangle_{L^2(P)} = K(s, x)$ on $D$. -/
  inner_field_eq : ∀ s x : domain, ⟪field s, field x⟫_ℝ = covKernel (s, x)
  /-- Positive marginal variance $K(s, s) > 0$ at every $s \in D$. -/
  diag_pos : ∀ s : domain, 0 < covKernel (s, s)

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

/-- Compactness instance on the subtype `proc.domain`. -/
instance instCompactSpaceDomain : CompactSpace proc.domain :=
  isCompact_iff_compactSpace.mp proc.isCompact_domain

/-- Nonemptiness of `proc.domain` deduced from `0 < volume.real proc.domain`. -/
theorem nonempty_domain : proc.domain.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have h0 := proc.volume_real_domain_pos
  simp [hempty] at h0

/-- Nonemptiness instance on `proc.domain`. -/
instance instNonemptyDomain : Nonempty proc.domain :=
  proc.nonempty_domain.to_subtype

/-- Symmetry of the covariance kernel $K(s, x) = K(x, s)$ on $D \times D$. -/
theorem covKernel_symm (s x : proc.domain) :
    proc.covKernel (s, x) = proc.covKernel (x, s) := by
  rw [← proc.inner_field_eq s x, ← proc.inner_field_eq x s, real_inner_comm]

/-- Cauchy–Schwarz bound $K(s, x)^2 \le K(s, s) K(x, x)$ for $s, x \in D$. -/
theorem covKernel_sq_le (s x : proc.domain) :
    proc.covKernel (s, x) ^ 2 ≤ proc.covKernel (s, s) * proc.covKernel (x, x) := by
  rw [← proc.inner_field_eq s x, ← proc.inner_field_eq s s, ← proc.inner_field_eq x x,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq_abs]
  calc |⟪proc.field s, proc.field x⟫_ℝ| ^ 2
      ≤ (‖proc.field s‖ * ‖proc.field x‖) ^ 2 := by
        gcongr
        exact abs_real_inner_le_norm (proc.field s) (proc.field x)
    _ = ‖proc.field s‖ ^ 2 * ‖proc.field x‖ ^ 2 := by ring

/-- Continuity of the field map $s \mapsto Y(s)$ from $D$ into $L^2(\Omega, P)$. -/
theorem continuous_field_subtype :
    Continuous (fun s : proc.domain ↦ proc.field s) := by
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  have hcont : Continuous (fun s : proc.domain ↦
      proc.covKernel (s, s) - 2 * proc.covKernel (s, s₀) + proc.covKernel (s₀, s₀)) := by
    have h1 : Continuous (fun s : proc.domain ↦ proc.covKernel (s, s)) :=
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)
    have h2 : Continuous (fun s : proc.domain ↦ proc.covKernel (s, s₀)) :=
      proc.covKernel.continuous.comp (continuous_id.prodMk continuous_const)
    exact (h1.sub (continuous_const.mul h2)).add continuous_const
  have h0 :
      proc.covKernel (s₀, s₀) - 2 * proc.covKernel (s₀, s₀) + proc.covKernel (s₀, s₀) = 0 := by
    ring
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
  have hnorm_sq : ‖proc.field s - proc.field s₀‖ ^ 2 =
      proc.covKernel (s, s) - 2 * proc.covKernel (s, s₀) + proc.covKernel (s₀, s₀) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (proc.field s) (proc.field s₀),
      proc.inner_field_eq s s, proc.inner_field_eq s s₀, proc.inner_field_eq s₀ s₀]
    ring
  have hbound : ‖proc.field s - proc.field s₀‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq]
    have hd := hδ hs
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (hnorm_sq ▸ sq_nonneg _)] at hd
    exact hd
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (proc.field s - proc.field s₀)]

/-- The closed Hilbert subspace $H = \overline{\mathrm{span}}\{Y(s) : s \in D\} \le L^2(P)$. -/
noncomputable def processHilbertSpace : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (Set.range fun s : proc.domain ↦ proc.field s)).topologicalClosure

/-- Completeness instance on `proc.processHilbertSpace`. -/
instance instCompleteSpaceProcessHilbertSpace : CompleteSpace proc.processHilbertSpace :=
  isClosed_closure.completeSpace_coe

/-- Every process value $Y(s)$ ($s \in D$) lies in `proc.processHilbertSpace`. -/
theorem field_mem_processHilbertSpace (s : proc.domain) :
    proc.field s ∈ proc.processHilbertSpace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, rfl⟩)

/-- The finite-dimensional subspace $H_n = \mathrm{span}\{Y(s_1), \dots, Y(s_n)\} \le L^2(P)$
spanned by observations at sampling locations $s_1, \dots, s_n \in D$. -/
noncomputable def sampleSubspace {n : ℕ} (s : Fin n → proc.domain) : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ proc.field (s i))

/-- Finite-dimensionality of `proc.sampleSubspace s`. -/
instance instFiniteDimensionalSampleSubspace {n : ℕ} (s : Fin n → proc.domain) :
    FiniteDimensional ℝ (proc.sampleSubspace s) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Completeness of `proc.sampleSubspace s`. -/
instance instCompleteSpaceSampleSubspace {n : ℕ} (s : Fin n → proc.domain) :
    CompleteSpace (proc.sampleSubspace s) :=
  FiniteDimensional.completeSpace ℝ (proc.sampleSubspace s)

/-- Inclusion $H_n \le H$. -/
theorem sampleSubspace_le_processHilbertSpace {n : ℕ} (s : Fin n → proc.domain) :
    proc.sampleSubspace s ≤ proc.processHilbertSpace := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact proc.field_mem_processHilbertSpace (s i)

/-- The Kriging / predictive process $Y_n^*(x) = \Pi[Y(x) \mid H_n]$ (Banerjee et al. 2008). -/
noncomputable def predictiveProcess {n : ℕ} (s : Fin n → proc.domain) (x : proc.domain) :
    Lp ℝ 2 P :=
  (proc.sampleSubspace s).starProjection (proc.field x)

/-- Unfolding equation for `CenteredSpatialProcess.predictiveProcess`. -/
theorem predictiveProcess_def {n : ℕ} (s : Fin n → proc.domain) (x : proc.domain) :
    proc.predictiveProcess s x = (proc.sampleSubspace s).starProjection (proc.field x) := rfl

/-- The predictive process value $Y_n^*(x)$ belongs to $H_n$. -/
theorem predictiveProcess_mem_sampleSubspace {n : ℕ} (s : Fin n → proc.domain) (x : proc.domain) :
    proc.predictiveProcess s x ∈ proc.sampleSubspace s :=
  Submodule.starProjection_apply_mem _ _

/-! ### 2. Sample Covariance Matrix, Ordered Eigenvalues, and Discrete KL Decomposition -/

/-- The $n \times n$ sample covariance matrix $V_n = (K(s_i, s_j))_{i,j=1}^n$. -/
def sampleCovMatrix {n : ℕ} (s : Fin n → proc.domain) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ proc.covKernel (s i, s j)

/-- Unfolding equation for `CenteredSpatialProcess.sampleCovMatrix`. -/
theorem sampleCovMatrix_def {n : ℕ} (s : Fin n → proc.domain) :
    proc.sampleCovMatrix s = Matrix.of fun i j ↦ proc.covKernel (s i, s j) := rfl

/-- Entrywise evaluation of `CenteredSpatialProcess.sampleCovMatrix`. -/
@[simp, grind =]
theorem sampleCovMatrix_apply {n : ℕ} (s : Fin n → proc.domain) (i j : Fin n) :
    proc.sampleCovMatrix s i j = proc.covKernel (s i, s j) := rfl

/-- Symmetry (`Matrix.IsHermitian`) of the sample covariance matrix $V_n$. -/
theorem isHermitian_sampleCovMatrix {n : ℕ} (s : Fin n → proc.domain) :
    (proc.sampleCovMatrix s).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, proc.covKernel_symm]

/-- Positive semidefiniteness of the sample covariance matrix $V_n$. -/
theorem posSemidef_sampleCovMatrix {n : ℕ} (s : Fin n → proc.domain) :
    (proc.sampleCovMatrix s).PosSemidef := by
  have hgram : proc.sampleCovMatrix s = Matrix.gram ℝ (fun i : Fin n ↦ proc.field (s i)) := by
    ext i j
    simp [Matrix.gram, proc.inner_field_eq]
  rw [hgram]
  exact Matrix.posSemidef_gram ℝ (fun i : Fin n ↦ proc.field (s i))

/-- Nonincreasingly ordered eigenvalues $\lambda_{n,0} \ge \lambda_{n,1} \ge \dots \ge
\lambda_{n,n-1} \ge 0$ of the sample covariance matrix $V_n$. -/
noncomputable def sampleEigenvalues {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) : ℝ :=
  (proc.isHermitian_sampleCovMatrix s).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/-- Nonnegativity of the sample covariance eigenvalues $\lambda_{n,i} \ge 0$. -/
theorem sampleEigenvalues_nonneg {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    0 ≤ proc.sampleEigenvalues s i :=
  (proc.posSemidef_sampleCovMatrix s).eigenvalues₀_nonneg _

/-- Antitonicity $\lambda_{n,i} \ge \lambda_{n,j}$ for $i \le j$. -/
theorem sampleEigenvalues_antitone {n : ℕ} (s : Fin n → proc.domain) :
    Antitone (proc.sampleEigenvalues s) := fun _ _ hij ↦
  (proc.isHermitian_sampleCovMatrix s).eigenvalues₀_antitone hij

/-- Sum of all eigenvalues equals the trace $\sum_{i=0}^{n-1} \lambda_{n,i} = \sum_{i=0}^{n-1}
K(s_i, s_i)$. -/
theorem sum_sampleEigenvalues_eq_trace {n : ℕ} (s : Fin n → proc.domain) :
    ∑ i : Fin n, proc.sampleEigenvalues s i = ∑ i : Fin n, proc.covKernel (s i, s i) := by
  have htr := (proc.isHermitian_sampleCovMatrix s).trace_eq_sum_eigenvalues
  let e : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  have hsum : ∑ i : Fin n, (proc.isHermitian_sampleCovMatrix s).eigenvalues i =
      ∑ i : Fin n, proc.sampleEigenvalues s i := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    simp only [Matrix.IsHermitian.eigenvalues, sampleEigenvalues, e, Equiv.trans_apply,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [← hsum]
  simpa [Matrix.trace, sampleCovMatrix] using htr.symm

/-- Canonical orthonormal eigenbasis of $V_n$ in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
noncomputable def sampleEigenvectorBasis {n : ℕ} (s : Fin n → proc.domain) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((proc.isHermitian_sampleCovMatrix s).eigenvectorBasis).reindex
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n)))

/-- The $i$-th orthonormal eigenvector $\mathbf{u}_i \in \mathbb{R}^n$ of $V_n$. -/
noncomputable def sampleEigenvector {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  proc.sampleEigenvectorBasis s i

/-- Unfolding equation for `CenteredSpatialProcess.sampleEigenvector`. -/
theorem sampleEigenvector_def {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    proc.sampleEigenvector s i = proc.sampleEigenvectorBasis s i := rfl

/-- Orthonormality of the sample eigenvectors $\{\mathbf{u}_i\}_{i=0}^{n-1}$. -/
theorem orthonormal_sampleEigenvector {n : ℕ} (s : Fin n → proc.domain) :
    Orthonormal ℝ (proc.sampleEigenvector s) :=
  (proc.sampleEigenvectorBasis s).orthonormal

/-- Eigenvalue equation $V_n \mathbf{u}_i = \lambda_{n,i} \mathbf{u}_i$. -/
theorem toEuclideanLin_sampleCovMatrix_eigenvector {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    (proc.sampleCovMatrix s).toEuclideanLin (proc.sampleEigenvector s i) =
      proc.sampleEigenvalues s i • proc.sampleEigenvector s i := by
  ext j
  let σ : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  have hmv := congrFun ((proc.isHermitian_sampleCovMatrix s).mulVec_eigenvectorBasis (σ.symm i)) j
  have heig : (proc.isHermitian_sampleCovMatrix s).eigenvalues (σ.symm i) =
      proc.sampleEigenvalues s i := by
    simp only [Matrix.IsHermitian.eigenvalues, sampleEigenvalues, σ, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply, finCongr_symm, finCongr_apply]
  rw [heig] at hmv
  simpa [sampleEigenvector, sampleEigenvectorBasis, σ,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hmv

/-- The $i$-th principal component $Z_i = \mathbf{u}_i^\top \mathbf{Y} = \sum_{j=0}^{n-1}
u_{i,j} Y(s_j) \in H_n$. -/
noncomputable def principalComponent {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) : Lp ℝ 2 P :=
  ∑ j : Fin n, (proc.sampleEigenvector s i).ofLp j • proc.field (s j)

/-- Unfolding equation for `CenteredSpatialProcess.principalComponent`. -/
theorem principalComponent_def {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    proc.principalComponent s i =
      ∑ j : Fin n, (proc.sampleEigenvector s i).ofLp j • proc.field (s j) := rfl

/-- Each principal component $Z_i$ lies in $H_n$. -/
theorem principalComponent_mem_sampleSubspace {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    proc.principalComponent s i ∈ proc.sampleSubspace s :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Inner product of principal components $\langle Z_i, Z_l \rangle = \lambda_{n,l} \delta_{il}$. -/
theorem inner_principalComponent {n : ℕ} (s : Fin n → proc.domain) (i l : Fin n) :
    ⟪proc.principalComponent s i, proc.principalComponent s l⟫_ℝ =
      if i = l then proc.sampleEigenvalues s l else 0 := by
  simp only [principalComponent, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial, proc.inner_field_eq]
  have hmv : ∀ m : Fin n, ∑ j : Fin n,
      (proc.sampleEigenvector s i).ofLp j * proc.covKernel (s j, s m) =
      ((proc.sampleCovMatrix s).toEuclideanLin (proc.sampleEigenvector s i)).ofLp m := fun m ↦ by
    change ∑ j : Fin n, (proc.sampleEigenvector s i).ofLp j * proc.covKernel (s j, s m) =
      ((proc.sampleCovMatrix s) *ᵥ (proc.sampleEigenvector s i).ofLp) m
    simp only [Matrix.mulVec, dotProduct, sampleCovMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [proc.covKernel_symm (s j) (s m), mul_comm]
  have hsum : ∑ m : Fin n, (proc.sampleEigenvector s l).ofLp m *
      ∑ j : Fin n, (proc.sampleEigenvector s i).ofLp j * proc.covKernel (s j, s m) =
      ⟪proc.sampleEigenvector s l,
        (proc.sampleCovMatrix s).toEuclideanLin (proc.sampleEigenvector s i)⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hmv m, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hsum, proc.toEuclideanLin_sampleCovMatrix_eigenvector s i, inner_smul_right]
  by_cases hil : i = l
  · subst hil
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, real_inner_self_eq_norm_sq,
      (proc.orthonormal_sampleEigenvector s).1 i, one_pow, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hil h).elim,
      (proc.orthonormal_sampleEigenvector s).inner_eq_zero (Ne.symm hil), mul_zero]

/-- Variance / squared norm of the $i$-th principal component: $\|Z_i\|^2 = \lambda_{n,i}$. -/
theorem norm_sq_principalComponent {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    ‖proc.principalComponent s i‖ ^ 2 = proc.sampleEigenvalues s i := by
  rw [← real_inner_self_eq_norm_sq, proc.inner_principalComponent]
  simp

/-- Discrete Karhunen–Loève orthogonal decomposition (Equation (5) of `arXiv:2311.03201v1`):
$Y(s_j) = \sum_{i=0}^{n-1} u_{i,j} Z_i$. -/
theorem sample_eq_sum_principalComponent {n : ℕ} (s : Fin n → proc.domain) (j : Fin n) :
    proc.field (s j) = ∑ i : Fin n, (proc.sampleEigenvector s i).ofLp j •
      proc.principalComponent s i := by
  simp only [principalComponent, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have horth_col : ∀ m : Fin n,
      ∑ i : Fin n, (proc.sampleEigenvector s i).ofLp j * (proc.sampleEigenvector s i).ofLp m =
        if m = j then 1 else 0 := fun m ↦ by
    let b := proc.sampleEigenvectorBasis s
    have hparseval := b.toHilbertBasis.tsum_inner_mul_inner (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single m (1 : ℝ))
    rw [tsum_fintype] at hparseval
    have hterm : ∀ i : Fin n,
        ⟪EuclideanSpace.single j (1 : ℝ), b.toHilbertBasis i⟫_ℝ *
          ⟪b.toHilbertBasis i, EuclideanSpace.single m (1 : ℝ)⟫_ℝ =
          (proc.sampleEigenvector s i).ofLp j * (proc.sampleEigenvector s i).ofLp m := fun i ↦ by
      rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right]
      simp [b, sampleEigenvector]
    simp_rw [hterm] at hparseval
    rw [hparseval, EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply, eq_comm]
  symm
  calc ∑ m : Fin n, ∑ i : Fin n,
        ((proc.sampleEigenvector s i).ofLp j * (proc.sampleEigenvector s i).ofLp m) •
          proc.field (s m)
      = ∑ m : Fin n, (∑ i : Fin n,
          (proc.sampleEigenvector s i).ofLp j * (proc.sampleEigenvector s i).ofLp m) •
            proc.field (s m) :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_smul.symm
    _ = ∑ m : Fin n, (if m = j then (1 : ℝ) else 0) • proc.field (s m) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [horth_col m]
    _ = proc.field (s j) := by simp

/-- Standardized discrete KL expansion (Equation (6) of `arXiv:2311.03201v1`):
$Y(s_j) = \sum_{i : \lambda_{n,i} > 0} \sqrt{\lambda_{n,i}} u_{i,j} \xi_i$, where
$\xi_i = \lambda_{n,i}^{-1/2} Z_i$ has unit variance. -/
theorem discrete_kl_expansion {n : ℕ} (s : Fin n → proc.domain) (j : Fin n) :
    proc.field (s j) = ∑ i : Fin n with 0 < proc.sampleEigenvalues s i,
      (Real.sqrt (proc.sampleEigenvalues s i) * (proc.sampleEigenvector s i).ofLp j) •
        ((Real.sqrt (proc.sampleEigenvalues s i))⁻¹ • proc.principalComponent s i) := by
  rw [proc.sample_eq_sum_principalComponent s j,
    ← Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ 0 < proc.sampleEigenvalues s i)
      Finset.univ)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos : 0 < proc.sampleEigenvalues s i := (Finset.mem_filter.mp hi).2
    have hne : Real.sqrt (proc.sampleEigenvalues s i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  · intro i _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have h0 : proc.sampleEigenvalues s i = 0 :=
      le_antisymm hnot (proc.sampleEigenvalues_nonneg s i)
    have hZ0 : proc.principalComponent s i = 0 := by
      rw [← norm_eq_zero]
      have hsq := proc.norm_sq_principalComponent s i
      rw [h0] at hsq
      nlinarith [norm_nonneg (proc.principalComponent s i)]
    simp [hZ0]

/-! ### 3. Continuous Kernel Integral Operator, KL Eigenvalues, and Analysis Operator -/

/-- Canonical finite Borel measure on `proc.domain` induced by Lebesgue `volume` on
$\mathbb{R}^d$. -/
noncomputable def domainMeasure : Measure proc.domain :=
  Measure.comap (Subtype.val : proc.domain → EuclideanSpace ℝ (Fin d)) volume

/-- Unfolding equation for `CenteredSpatialProcess.domainMeasure`. -/
theorem domainMeasure_def :
    proc.domainMeasure = Measure.comap Subtype.val volume := rfl

/-- Measurability of the subtype embedding `proc.domain → EuclideanSpace ℝ (Fin d)`. -/
theorem measurableEmbedding_domainVal :
    MeasurableEmbedding (Subtype.val : proc.domain → EuclideanSpace ℝ (Fin d)) :=
  MeasurableEmbedding.subtype_coe proc.isCompact_domain.measurableSet

/-- Total measure of `proc.domain` under `domainMeasure` equals `volume proc.domain`. -/
theorem domainMeasure_univ :
    proc.domainMeasure Set.univ = volume proc.domain := by
  rw [domainMeasure, proc.measurableEmbedding_domainVal.comap_apply, Set.image_univ,
    Subtype.range_coe]

/-- Real measure of `Set.univ` under `domainMeasure` equals `volume.real proc.domain`. -/
theorem domainMeasure_real_univ :
    proc.domainMeasure.real Set.univ = volume.real proc.domain := by
  simp [measureReal_def, proc.domainMeasure_univ]

/-- Finiteness instance for `proc.domainMeasure`. -/
instance instIsFiniteMeasureDomainMeasure : IsFiniteMeasure proc.domainMeasure := by
  refine ⟨?_⟩
  rw [proc.domainMeasure_univ]
  exact proc.isCompact_domain.measure_lt_top

/-- Bridge relating integrals over `proc.domain` against `domainMeasure` to set integrals on
`proc.domain` against `volume`. -/
theorem integral_domainMeasure_eq_setIntegral (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ s : proc.domain, f s ∂proc.domainMeasure = ∫ s in proc.domain, f s :=
  integral_subtype_comap proc.isCompact_domain.measurableSet f

/-- Hilbert–Schmidt integral operator $T_K : L^2(D) \toL[\mathbb{R}] L^2(D)$ associated with the
continuous covariance kernel $K \in C(D \times D, \mathbb{R})$. -/
noncomputable def kernelIntegralOp :
    Lp ℝ 2 proc.domainMeasure →L[ℝ] Lp ℝ 2 proc.domainMeasure :=
  hilbertSchmidtIntegralCLM
    (proc.covKernel.toLp 2 (proc.domainMeasure.prod proc.domainMeasure) ℝ)

/-- Compactness of `proc.kernelIntegralOp`. -/
theorem isCompactOperator_kernelIntegralOp :
    IsCompactOperator proc.kernelIntegralOp :=
  isCompactOperator_hilbertSchmidtIntegralCLM _

/-- Positivity (and self-adjointness) of `proc.kernelIntegralOp`. -/
theorem isPositive_kernelIntegralOp :
    proc.kernelIntegralOp.IsPositive :=
  isPositive_hilbertSchmidtIntegralCLM_of_posSemidef fun n x ↦ by
    have hgram : (Matrix.of fun i j ↦ proc.covKernel (x i, x j)) =
        Matrix.gram ℝ (fun i : Fin n ↦ proc.field (x i)) := by
      ext i j
      simp [Matrix.gram, proc.inner_field_eq]
    rw [hgram]
    exact Matrix.posSemidef_gram ℝ (fun i : Fin n ↦ proc.field (x i))

/-- Nonincreasing Karhunen–Loève eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge 0$ of the
covariance integral operator $T_K$, defined via its singular values / approximation numbers. -/
noncomputable def klEigenvalue (i : ℕ) : ℝ :=
  (proc.kernelIntegralOp.singularValue i : ℝ)

/-- Unfolding equation for `CenteredSpatialProcess.klEigenvalue`. -/
theorem klEigenvalue_def (i : ℕ) :
    proc.klEigenvalue i = (proc.kernelIntegralOp.singularValue i : ℝ) := rfl

/-- Nonnegativity of the Karhunen–Loève eigenvalues $\lambda_i \ge 0$. -/
theorem klEigenvalue_nonneg (i : ℕ) : 0 ≤ proc.klEigenvalue i :=
  NNReal.coe_nonneg _

/-- Antitonicity $\lambda_i \ge \lambda_j$ for $i \le j$. -/
theorem klEigenvalue_antitone : Antitone proc.klEigenvalue := fun _ _ hij ↦
  NNReal.coe_le_coe.mpr (proc.kernelIntegralOp.antitone_singularValue hij)

/-- Continuous spatial profile $s \mapsto \langle Y(s), u \rangle_{L^2(P)}$ on $D$ associated to
$u \in H$. -/
noncomputable def analysisContMap (u : proc.processHilbertSpace) : C(proc.domain, ℝ) :=
  ⟨fun s : proc.domain ↦ ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ,
    proc.continuous_field_subtype.inner continuous_const⟩

/-- Pointwise evaluation of `CenteredSpatialProcess.analysisContMap`. -/
@[simp] theorem analysisContMap_apply (u : proc.processHilbertSpace) (s : proc.domain) :
    proc.analysisContMap u s = ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ := rfl

/-- Analysis operator $S : H \toL[\mathbb{R}] L^2(D)$ sending $u \in H$ to the continuous function
$s \mapsto \langle Y(s), u \rangle_{L^2(P)}$. -/
noncomputable def analysisOp :
    proc.processHilbertSpace →L[ℝ] Lp ℝ 2 proc.domainMeasure :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [(proc.analysisContMap (u + v)).coeFn_toLp (p := 2)
            (μ := proc.domainMeasure) (𝕜 := ℝ),
          (proc.analysisContMap u).coeFn_toLp (p := 2) (μ := proc.domainMeasure) (𝕜 := ℝ),
          (proc.analysisContMap v).coeFn_toLp (p := 2) (μ := proc.domainMeasure) (𝕜 := ℝ),
          Lp.coeFn_add ((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ)
            ((proc.analysisContMap v).toLp 2 proc.domainMeasure ℝ)] with s h1 h2 h3 hadd
        rw [h1, hadd, Pi.add_apply, h2, h3]
        simp [analysisContMap, inner_add_right]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [(proc.analysisContMap (c • u)).coeFn_toLp (p := 2)
            (μ := proc.domainMeasure) (𝕜 := ℝ),
          (proc.analysisContMap u).coeFn_toLp (p := 2) (μ := proc.domainMeasure) (𝕜 := ℝ),
          Lp.coeFn_smul c ((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ)] with s h1 h2 hsmul
        change ((proc.analysisContMap (c • u)).toLp 2 proc.domainMeasure ℝ) s =
          (c • (proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ) s
        rw [h1, hsmul, Pi.smul_apply, h2]
        simp [analysisContMap, inner_smul_right] }
    (Real.sqrt (∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure))
    (fun u ↦ by
      change ‖(proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ‖ ≤ _
      have hsq : ‖(proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ‖ ^ 2 ≤
          (∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure) * ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hint_eq : ∫ s : proc.domain,
            ⟪((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ) s,
              ((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ) s⟫_ℝ
              ∂proc.domainMeasure =
            ∫ s : proc.domain, ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [(proc.analysisContMap u).coeFn_toLp (p := 2)
            (μ := proc.domainMeasure) (𝕜 := ℝ)] with s hs
          rw [hs, RCLike.inner_apply, conj_trivial, sq]
          rfl
        rw [hint_eq]
        have hdiag_int : Integrable (fun s : proc.domain ↦ proc.covKernel (s, s))
            proc.domainMeasure :=
          (⟨fun s : proc.domain ↦ proc.covKernel (s, s),
            proc.covKernel.continuous.comp (continuous_id.prodMk continuous_id)⟩ :
              C(proc.domain, ℝ)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcs_int : Integrable (fun s : proc.domain ↦ ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ ^ 2)
            proc.domainMeasure :=
          ((proc.analysisContMap u).continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc ∫ s : proc.domain, ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure
            ≤ ∫ s : proc.domain, proc.covKernel (s, s) * ‖u‖ ^ 2 ∂proc.domainMeasure := by
              refine integral_mono hcs_int (hdiag_int.mul_const _) fun s ↦ ?_
              have hfs : ‖proc.field s‖ ^ 2 = proc.covKernel (s, s) := by
                rw [← real_inner_self_eq_norm_sq, proc.inner_field_eq]
              calc ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ ^ 2
                  ≤ (‖proc.field s‖ * ‖(u : Lp ℝ 2 P)‖) ^ 2 := by
                    rw [← sq_abs]
                    gcongr
                    exact abs_real_inner_le_norm (proc.field s) (u : Lp ℝ 2 P)
                _ = proc.covKernel (s, s) * ‖u‖ ^ 2 := by
                  rw [mul_pow, hfs]; rfl
          _ = (∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure) * ‖u‖ ^ 2 :=
              integral_mul_const _ _
      have hdiag_nn : 0 ≤ ∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure :=
        integral_nonneg fun s ↦ (proc.diag_pos s).le
      have hprod_nn : 0 ≤ Real.sqrt (∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure) *
          ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
      have hsq' : ‖(proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ‖ ^ 2 ≤
          (Real.sqrt (∫ s : proc.domain, proc.covKernel (s, s) ∂proc.domainMeasure) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hdiag_nn]
        exact hsq
      nlinarith [norm_nonneg ((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ)])

/-- Squared $L^2(D)$ norm of `proc.analysisOp u` equals $\int_D \langle Y(s), u \rangle^2\,ds$. -/
theorem norm_sq_analysisOp (u : proc.processHilbertSpace) :
    ‖proc.analysisOp u‖ ^ 2 =
      ∫ s : proc.domain, ⟪proc.field s, (u : Lp ℝ 2 P)⟫_ℝ ^ 2 ∂proc.domainMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  change ∫ s : proc.domain,
      ⟪((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ) s,
        ((proc.analysisContMap u).toLp 2 proc.domainMeasure ℝ) s⟫_ℝ ∂proc.domainMeasure = _
  refine integral_congr_ae ?_
  filter_upwards [(proc.analysisContMap u).coeFn_toLp (p := 2)
    (μ := proc.domainMeasure) (𝕜 := ℝ)] with s hs
  rw [hs, RCLike.inner_apply, conj_trivial, sq]
  rfl

/-- Hilbert-space kernel identity: for every $g \in L^2(D)$ and $s \in D$,
$\langle Y(s), S^* g \rangle_{L^2(P)} = \int_D K(s, x) g(x)\,dx$. -/
theorem inner_field_analysisOp_adjoint (s : proc.domain) (g : Lp ℝ 2 proc.domainMeasure) :
    ⟪proc.field s, ((proc.analysisOp.adjoint g : proc.processHilbertSpace) : Lp ℝ 2 P)⟫_ℝ =
      ∫ x : proc.domain, proc.covKernel (s, x) * g x ∂proc.domainMeasure := by
  let ys : proc.processHilbertSpace := ⟨proc.field s, proc.field_mem_processHilbertSpace s⟩
  have hadj : ⟪ys, proc.analysisOp.adjoint g⟫_ℝ = ⟪proc.analysisOp ys, g⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right proc.analysisOp ys g
  change ⟪ys, proc.analysisOp.adjoint g⟫_ℝ = _
  rw [hadj, L2.inner_def]
  change ∫ x : proc.domain,
      ⟪((proc.analysisContMap ys).toLp 2 proc.domainMeasure ℝ) x, g x⟫_ℝ ∂proc.domainMeasure = _
  refine integral_congr_ae ?_
  filter_upwards [(proc.analysisContMap ys).coeFn_toLp (p := 2)
    (μ := proc.domainMeasure) (𝕜 := ℝ)] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  dsimp only [analysisContMap, ContinuousMap.coe_mk, ys]
  rw [proc.inner_field_eq x s, proc.covKernel_symm x s]

/-- Factorization $S \circL S^* = T_K$ of the covariance integral operator through the analysis
operator $S$. -/
theorem analysisOp_comp_adjoint :
    proc.analysisOp.comp proc.analysisOp.adjoint = proc.kernelIntegralOp := by
  ext g
  set K_Lp := proc.covKernel.toLp 2 (proc.domainMeasure.prod proc.domainMeasure) ℝ
  have hK_prod : ∀ᵐ s ∂proc.domainMeasure, ∀ᵐ x ∂proc.domainMeasure,
      K_Lp (s, x) = proc.covKernel (s, x) :=
    Measure.ae_ae_of_ae_prod
      (proc.covKernel.coeFn_toLp (p := 2) (μ := proc.domainMeasure.prod proc.domainMeasure)
        (𝕜 := ℝ))
  filter_upwards [(proc.analysisContMap (proc.analysisOp.adjoint g)).coeFn_toLp (p := 2)
      (μ := proc.domainMeasure) (𝕜 := ℝ),
    coeFn_hilbertSchmidtIntegralCLM K_Lp g, hK_prod] with s hs hTK hK
  change ((proc.analysisContMap (proc.analysisOp.adjoint g)).toLp 2 proc.domainMeasure ℝ) s =
    (hilbertSchmidtIntegralCLM K_Lp g) s
  rw [hs, hTK]
  dsimp only [analysisContMap, ContinuousMap.coe_mk]
  rw [proc.inner_field_analysisOp_adjoint s g]
  refine integral_congr_ae ?_
  filter_upwards [hK] with x hx
  rw [hx]

/-- Inner product identity $\langle g_1, T_K g_2 \rangle_{L^2(D)} = \langle S^* g_1, S^* g_2
\rangle_H$. -/
theorem inner_kernelIntegralOp_eq_inner_adjoint (g₁ g₂ : Lp ℝ 2 proc.domainMeasure) :
    ⟪g₁, proc.kernelIntegralOp g₂⟫_ℝ =
      ⟪proc.analysisOp.adjoint g₁, proc.analysisOp.adjoint g₂⟫_ℝ := by
  rw [← proc.analysisOp_comp_adjoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Existence of an orthonormal eigenvector Hilbert basis `(s, e, nu)` of `proc.kernelIntegralOp`
with nonnegative eigenvalues `nu i ≥ 0`, `nu → 0` along `cofinite`, and adjoint norm identity
`‖proc.analysisOp.adjoint (e i)‖ ^ 2 = nu i`. -/
theorem exists_kl_eigensystem :
    ∃ (s : Set (Lp ℝ 2 proc.domainMeasure))
      (e : HilbertBasis s ℝ (Lp ℝ 2 proc.domainMeasure)) (nu : s → ℝ),
      ⇑e = ((↑) : s → Lp ℝ 2 proc.domainMeasure) ∧
      (∀ i : s, proc.kernelIntegralOp (e i) = nu i • e i) ∧
      (∀ i : s, 0 ≤ nu i) ∧
      Tendsto nu cofinite (𝓝 0) ∧
      (∀ i : s, ‖proc.analysisOp.adjoint (e i)‖ ^ 2 = nu i) := by
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      proc.isCompactOperator_kernelIntegralOp proc.isPositive_kernelIntegralOp.isSymmetric
  have hTe (i : s) : proc.kernelIntegralOp (e i) = nu i • e i := by
    rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hpos := proc.isPositive_kernelIntegralOp.inner_nonneg_right (e i)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
      at hpos
  have hnorm_eq (i : s) : ‖proc.kernelIntegralOp (e i)‖ = nu i := by
    rw [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, abs_of_nonneg (hnu_nn i)]
  have hnull : Tendsto nu cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using
      e.orthonormal.tendsto_norm_apply_cofinite proc.isCompactOperator_kernelIntegralOp
  have hadj_norm_sq (i : s) : ‖proc.analysisOp.adjoint (e i)‖ ^ 2 = nu i := by
    rw [← real_inner_self_eq_norm_sq, ← proc.inner_kernelIntegralOp_eq_inner_adjoint, hTe i,
      inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  exact ⟨s, e, nu, he_coe, hTe, hnu_nn, hnull, hadj_norm_sq⟩

end CenteredSpatialProcess

end ProcessSetup

end Papers.arxiv_2311_03201
