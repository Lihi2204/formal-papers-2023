module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Problem Model, Empirical Lipschitz Constants, and Standing Assumptions

This module formalizes the core mathematical objects, variational model, Augmented Lagrangian
bias identity, empirical Lipschitz constants, and standing/regime assumptions from
`arXiv:2305.01055v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01055».expectedMatrix`, `Papers.«arxiv-2305.01055».estimatorError`:
  entrywise expectation $\mathbb{E}[M]$ of a random matrix and estimation error
  $\delta(\bar{M}, M) = \bar{M} - \mathbb{E}[M]$.
- `Papers.«arxiv-2305.01055».gramMinEig`, `Papers.«arxiv-2305.01055».gramMaxEig`:
  extreme eigenvalues $\lambda_{\min}(A^T A)$ and $\lambda_{\max}(A^T A)$ of the Gram matrix.
- `Papers.«arxiv-2305.01055».IsProperEReal`, `Papers.«arxiv-2305.01055».criticalSet`,
  `Papers.«arxiv-2305.01055».criticalSetReal`, `Papers.«arxiv-2305.01055».compositeObj`,
  `Papers.«arxiv-2305.01055».augLagrangian`, `Papers.«arxiv-2305.01055».proximalSet`:
  properness, Mordukhovich limiting criticality, composite objective, Augmented Lagrangian, and
  proximal minimizer set.
- `Papers.«arxiv-2305.01055».expected_augLagrangian_sub_eq`:
  exact bias identity $\mathbb{E}[\mathcal{L}_\beta(x, y, z; \bar{M})] -
  \mathcal{L}_\beta(x, y, z; \mathbb{E}[M]) = \frac{\beta}{2}\mathbb{E}[\|\delta(\bar{M}, M)x\|^2]$.
- `Papers.«arxiv-2305.01055».eEmpiricalLipschitz`, `Papers.«arxiv-2305.01055».empiricalLipschitz`,
  `Papers.«arxiv-2305.01055».eGlobalLipschitz`:
  extended and real empirical Lipschitz constants along a sequence and global Lipschitz constant.
- `Papers.«arxiv-2305.01055».HasSurjectiveBoundedVar`,
  `Papers.«arxiv-2305.01055».HasFullRankExpectation`,
  `Papers.«arxiv-2305.01055».IsBoundedTrajectory`,
  `Papers.«arxiv-2305.01055».HasSubgaussianEntries`,
  `Papers.«arxiv-2305.01055».HasBoundedHessian`:
  standing and regime-specific assumptions on $M$, iterates, and $\nabla^2 h$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`):
- Problem `\eqref{eq:9}`, `\eqref{eq:25}` (L383–410) and `\eqref{lagrangian_estimator_defin}`
  (L872–874): `compositeObj`, `augLagrangian`, `criticalSet`, `IsProperEReal`.
- `\label{assum:1}` (L426–432): `HasSurjectiveBoundedVar`.
- `\label{corollary:1}` (L747–749): `gramMinEig`, `HasFullRankExpectation`.
- `\label{empirical_lipschitz_defin}` (L775–784): `eEmpiricalLipschitz`, `empiricalLipschitz`.
- Unlabelled Remark (L883–910): `expected_augLagrangian_sub_eq`.
- `\label{subgaussian_random_variable_defin}` (L990–999), `\label{assum:4}` (L1029–1030),
  `\eqref{eq:error matrix general}` (L1040–1048): `IsSubgaussianRV`, `subgaussianPsi2Norm`,
  `HasSubgaussianEntries`, `estimatorError`.
- `\label{bounded_hessian_assumption}` (L1505–1510): `HasBoundedHessian`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

private lemma memLp_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_sum_finset s h2), ih h2]

/-! ### 1. Matrix Expectation, Estimation Error, and Gram Extreme Eigenvalues -/

section MatrixCarriers

/-- Entrywise expectation $\mathbb{E}[M]$ of a random matrix
$M : \Omega \to \mathbb{R}^{m \times n}$ with respect to a measure $\mu$. -/
def expectedMatrix {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (M : Ω → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ

theorem expectedMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (M : Ω → Matrix (Fin m) (Fin n) ℝ) :
    expectedMatrix μ M = Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ := by rfl

@[simp, grind =]
theorem expectedMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (M : Ω → Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    expectedMatrix μ M i j = ∫ ω, M ω i j ∂μ := by rfl

@[simp]
theorem expectedMatrix_const {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix (Fin m) (Fin n) ℝ) :
    expectedMatrix μ (fun _ ↦ A) = A := by
  ext i j
  simp

/-- The matrix estimation error $\delta(\bar{M}, M) = \bar{M} - \mathbb{E}[M]$. -/
def estimatorError {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (MBar : Matrix (Fin m) (Fin n) ℝ)
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  MBar - expectedMatrix μ M

theorem estimatorError_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (MBar : Matrix (Fin m) (Fin n) ℝ)
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) :
    estimatorError μ MBar M = MBar - expectedMatrix μ M := by rfl

@[simp, grind =]
theorem estimatorError_apply {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (MBar : Matrix (Fin m) (Fin n) ℝ)
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    estimatorError μ MBar M i j = MBar i j - expectedMatrix μ M i j := by rfl

/-- Smallest eigenvalue $\lambda_{\min}(A^T A)$ of the symmetric Gram matrix $A^T A$. -/
def gramMinEig {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Matrix.isHermitian_conjTranspose_mul_self A).minEigenvalue

theorem gramMinEig_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    gramMinEig A = (Matrix.isHermitian_conjTranspose_mul_self A).minEigenvalue := by rfl

/-- Largest eigenvalue $\lambda_{\max}(A^T A)$ of the symmetric Gram matrix $A^T A$. -/
def gramMaxEig {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Matrix.isHermitian_conjTranspose_mul_self A).maxEigenvalue

theorem gramMaxEig_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    gramMaxEig A = (Matrix.isHermitian_conjTranspose_mul_self A).maxEigenvalue := by rfl

/-- Adjoint identity $\langle z, A x \rangle = \langle A^T z, x \rangle$ on Euclidean space. -/
theorem inner_toEuclideanLin_eq_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪z, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin z, x⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_transpose_mul_self_inner {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (Aᴴ * A).toEuclideanLin v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simpa using Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin m) (Fin m) ℝ) v

/-- Quadratic-form lower and upper bounds $\lambda_{\min}(A^T A)\|v\|^2 \le \|A v\|^2 \le
\lambda_{\max}(A^T A)\|v\|^2$ for every $v \in \mathbb{R}^n$. -/
theorem gramMinEig_mul_norm_sq_le {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    gramMinEig A * ‖v‖ ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 ∧
      ‖A.toEuclideanLin v‖ ^ 2 ≤ gramMaxEig A * ‖v‖ ^ 2 := by
  rw [toEuclideanLin_transpose_mul_self_inner, gramMinEig_def, gramMaxEig_def]
  let hH := Matrix.isHermitian_conjTranspose_mul_self A
  exact ⟨by simpa using hH.minEigenvalue_mul_norm_sq_le_re_inner v,
    by simpa using hH.re_inner_le_maxEigenvalue_mul_norm_sq v⟩

/-- Existence of a unit vector $u \in \mathbb{R}^n$ attaining
$\|A u\|^2 = \lambda_{\min}(A^T A)$. -/
theorem exists_unit_norm_sq_eq_gramMinEig {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖A.toEuclideanLin u‖ ^ 2 = gramMinEig A := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self A
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let u : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis i
  refine ⟨u, hH.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [toEuclideanLin_transpose_mul_self_inner, hH.toEuclideanLin_eigenvectorBasis,
    inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one, gramMinEig_def, ← hi]
  simp

/-- For every matrix $A$, $\lambda_{\min}(A^T A) \ge 0$. -/
theorem gramMinEig_nonneg {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ gramMinEig A := by
  obtain ⟨u, -, hu⟩ := exists_unit_norm_sq_eq_gramMinEig A
  rw [← hu]
  positivity

/-- Exact equality $\lambda_{\max}(A^T A) = \|A\|^2$ for the induced $\ell_2$ operator norm. -/
theorem gramMaxEig_eq_norm_sq {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    gramMaxEig A = ‖A‖ ^ 2 := by
  rw [gramMaxEig_def, Matrix.IsHermitian.maxEigenvalue_def]
  simpa using (Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A).symm

end MatrixCarriers

/-! ### 2. Variational Analysis, Composite Objective, and Augmented Lagrangian -/

section VariationalModel

/-- An extended-real function $P : E \to \overline{\mathbb{R}}$ is proper in the optimization sense
($P : E \to \mathbb{R} \cup \{+\infty\}$ with nonempty effective domain) if $P$ never takes the
value $-\infty$ and attains a finite value at some point. -/
def IsProperEReal {E : Type*} (P : E → EReal) : Prop :=
  (∀ y, P y ≠ ⊥) ∧ ∃ y, P y ≠ ⊤

theorem isProperEReal_def {E : Type*} (P : E → EReal) :
    IsProperEReal P = ((∀ y, P y ≠ ⊥) ∧ ∃ y, P y ≠ ⊤) := by rfl

@[simp, grind =]
theorem isProperEReal_iff {E : Type*} {P : E → EReal} :
    IsProperEReal P ↔ (∀ y, P y ≠ ⊥) ∧ ∃ y, P y ≠ ⊤ := by rfl

/-- Set of critical points $\mathrm{Crit}\,\psi = \{x \in H \mid 0 \in \partial \psi(x)\}$ of an
extended-real functional $\psi : H \to \overline{\mathbb{R}}$ on a real Hilbert space, defined via
`VariationalAnalysis.innerLimitingSubdiff`. -/
def criticalSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → EReal) : Set H :=
  {x | (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff ψ x}

theorem criticalSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → EReal) :
    criticalSet ψ = {x | (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff ψ x} := by rfl

@[simp, grind =]
theorem mem_criticalSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → EReal} {x : H} :
    x ∈ criticalSet ψ ↔ (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff ψ x := by rfl

/-- Set of critical points of a real-valued function $f : H \to \mathbb{R}$ viewed as an
extended-real functional $x \mapsto (f(x) : \overline{\mathbb{R}})$. -/
def criticalSetReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) : Set H :=
  criticalSet fun x ↦ (f x : EReal)

theorem criticalSetReal_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) : criticalSetReal f = criticalSet (fun x ↦ (f x : EReal)) := by rfl

@[simp, grind =]
theorem mem_criticalSetReal_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {x : H} :
    x ∈ criticalSetReal f ↔
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal)) x := by rfl

/-- For a $C^1$ function $f : H \to \mathbb{R}$ on a complete real inner product space,
$x \in \mathrm{Crit}\,f$ if and only if $\nabla f(x) = 0$. -/
theorem mem_criticalSetReal_iff_gradient_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 1 f x) :
    x ∈ criticalSetReal f ↔ gradient f x = 0 := by
  rw [mem_criticalSetReal_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf, Set.mem_singleton_iff,
    map_zero]
  have hfderiv : fderiv ℝ f x = InnerProductSpace.toDual ℝ H (gradient f x) := by
    change fderiv ℝ f x = (InnerProductSpace.toDual ℝ H)
      ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x))
    exact ((InnerProductSpace.toDual ℝ H).apply_symm_apply (fderiv ℝ f x)).symm
  rw [hfderiv]
  exact ⟨fun h ↦ (InnerProductSpace.toDual ℝ H).injective (by simpa using h.symm),
    fun h ↦ by simp [h]⟩

/-- Proximal minimizer set $\mathrm{prox}_{\tau P}(u) =
\arg\min_y \{\tau P(y) + \frac{1}{2}\|y - u\|^2\}$ restricted to proper points $P(y) \ne \top$. -/
def proximalSet {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → EReal) (τ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | P y ≠ ⊤ ∧
    IsMinOn (fun y' ↦ (τ : EReal) * P y' + (((1 / 2 : ℝ) * ‖y' - u‖ ^ 2 : ℝ) : EReal)) Set.univ y}

theorem proximalSet_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → EReal) (τ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    proximalSet P τ u = {y | P y ≠ ⊤ ∧
      IsMinOn (fun y' ↦ (τ : EReal) * P y' + (((1 / 2 : ℝ) * ‖y' - u‖ ^ 2 : ℝ) : EReal))
        Set.univ y} := by rfl

@[simp, grind =]
theorem mem_proximalSet_iff {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → EReal} {τ : ℝ}
    {u y : EuclideanSpace ℝ (Fin n)} :
    y ∈ proximalSet P τ u ↔ P y ≠ ⊤ ∧
      IsMinOn (fun y' ↦ (τ : EReal) * P y' + (((1 / 2 : ℝ) * ‖y' - u‖ ^ 2 : ℝ) : EReal))
        Set.univ y := by rfl

/-- Composite objective $x \mapsto h(x) + P(A x)$ on $\mathbb{R}^n$ for a smooth term
$h : \mathbb{R}^n \to \mathbb{R}$, nonsmooth term $P : \mathbb{R}^m \to \overline{\mathbb{R}}$, and
linear operator $A \in \mathbb{R}^{m \times n}$. -/
def compositeObj {m n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (h x : EReal) + P (A.toEuclideanLin x)

theorem compositeObj_def {m n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj h P A x = (h x : EReal) + P (A.toEuclideanLin x) := by rfl

@[simp, grind =]
theorem compositeObj_apply {m n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin m) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj h P A x = (h x : EReal) + P (A.toEuclideanLin x) := by rfl

/-- Augmented Lagrangian $\mathcal{L}_\beta(x, y, z; A) = h(x) + P(y) - \langle z, A x - y \rangle +
\frac{\beta}{2}\|A x - y\|^2$ associated with matrix $A$ and penalty parameter $\beta$. -/
def augLagrangian {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : EuclideanSpace ℝ (Fin n)) : EReal :=
  P y + ((h x - ⟪z, A.toEuclideanLin x - y⟫_ℝ + (β / 2) * ‖A.toEuclideanLin x - y‖ ^ 2 : ℝ) : EReal)

theorem augLagrangian_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    augLagrangian h P β A x y z = P y +
      ((h x - ⟪z, A.toEuclideanLin x - y⟫_ℝ +
        (β / 2) * ‖A.toEuclideanLin x - y‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Real-valued smooth coupling part $\mathcal{L}_\beta(x, y, z; A) - P(y)$ of the Augmented
Lagrangian. -/
def augLagrangianSmoothPart {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x y z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h x - ⟪z, A.toEuclideanLin x - y⟫_ℝ + (β / 2) * ‖A.toEuclideanLin x - y‖ ^ 2

theorem augLagrangianSmoothPart_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x y z : EuclideanSpace ℝ (Fin n)) :
    augLagrangianSmoothPart h β A x y z =
      h x - ⟪z, A.toEuclideanLin x - y⟫_ℝ + (β / 2) * ‖A.toEuclideanLin x - y‖ ^ 2 := by rfl

@[simp, grind =]
theorem augLagrangian_eq_add_smoothPart {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    augLagrangian h P β A x y z = P y + (augLagrangianSmoothPart h β A x y z : EReal) := by rfl

/-- When $P(y)$ is finite, the real value of $\mathcal{L}_\beta(x, y, z; A)$ equals
$(P(y)).\mathrm{toReal} + \mathrm{augLagrangianSmoothPart}$. -/
theorem toReal_augLagrangian {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x y z : EuclideanSpace ℝ (Fin n)) (hbot : P y ≠ ⊥) (htop : P y ≠ ⊤) :
    (augLagrangian h P β A x y z).toReal =
      (P y).toReal + augLagrangianSmoothPart h β A x y z := by
  rw [augLagrangian_eq_add_smoothPart]
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

/-- Exact bias identity for the Augmented Lagrangian evaluated at an unbiased matrix estimator
$\bar{M}$ with $\mathbb{E}[\bar{M}] = \mathbb{E}[M]$ (at any point $y$ with finite $P(y)$):
$\mathbb{E}[\mathcal{L}_\beta(x, y, z; \bar{M})] - \mathcal{L}_\beta(x, y, z; \mathbb{E}[M]) =
\frac{\beta}{2}\mathbb{E}[\|\delta(\bar{M}, M) x\|^2]$. -/
theorem expected_augLagrangian_sub_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin n) → EReal) (β : ℝ)
    (MBar M : Ω → Matrix (Fin n) (Fin n) ℝ)
    (x y z : EuclideanSpace ℝ (Fin n))
    (hbot : P y ≠ ⊥) (htop : P y ≠ ⊤)
    (hMBar_lp : ∀ i j, MemLp (fun ω ↦ MBar ω i j) 2 μ)
    (hunbiased : expectedMatrix μ MBar = expectedMatrix μ M) :
    (∫ ω, (augLagrangian h P β (MBar ω) x y z).toReal ∂μ) -
        (augLagrangian h P β (expectedMatrix μ M) x y z).toReal =
      (β / 2) * ∫ ω, ‖(estimatorError μ (MBar ω) M).toEuclideanLin x‖ ^ 2 ∂μ := by
  let EM := expectedMatrix μ M
  let δ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (MBar ω - EM).toEuclideanLin x
  have hMBar_int : ∀ i j, Integrable (fun ω ↦ MBar ω i j) μ :=
    fun i j ↦ (hMBar_lp i j).integrable one_le_two
  have hδ_coord : ∀ i : Fin n,
      (fun ω ↦ (δ ω).ofLp i) = fun ω ↦ ∑ j : Fin n, (MBar ω i j - EM i j) * x.ofLp j := by
    intro i; ext ω
    have hclm := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) (MBar ω - EM) x i
    rw [Matrix.toEuclideanCLM_apply] at hclm
    simpa [δ] using hclm
  have hδ_lp : ∀ i : Fin n, MemLp (fun ω ↦ (δ ω).ofLp i) 2 μ := by
    intro i; rw [hδ_coord i]
    exact memLp_sum_finset Finset.univ fun j _ ↦
      ((hMBar_lp i j).sub (memLp_const (EM i j))).mul_const (x.ofLp j)
  have hδ_int : ∀ i : Fin n, Integrable (fun ω ↦ (δ ω).ofLp i) μ :=
    fun i ↦ (hδ_lp i).integrable one_le_two
  have hδ_mean : ∀ i : Fin n, ∫ ω, (δ ω).ofLp i ∂μ = 0 := by
    intro i
    rw [hδ_coord i]
    let f : Fin n → Ω → ℝ := fun j ω ↦ (MBar ω i j - EM i j) * x.ofLp j
    have hf : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (f j) μ := fun j _ ↦
      ((hMBar_int i j).sub (integrable_const _)).mul_const _
    change (∫ ω, ∑ j ∈ Finset.univ, f j ω ∂μ) = 0
    rw [integral_sum_finset Finset.univ hf]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [f]
    rw [integral_mul_const, integral_sub (hMBar_int i j) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have hij : ∫ ω, MBar ω i j ∂μ = EM i j := by
      dsimp only [EM]
      rw [← expectedMatrix_apply, hunbiased]
    rw [hij, sub_self, zero_mul]
  have hinter_int : ∀ w : EuclideanSpace ℝ (Fin n), Integrable (fun ω ↦ ⟪w, δ ω⟫_ℝ) μ := by
    intro w
    have heq : (fun ω ↦ ⟪w, δ ω⟫_ℝ) = fun ω ↦ ∑ i : Fin n, w.ofLp i * (δ ω).ofLp i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact integrable_sum_finset Finset.univ fun i _ ↦ (hδ_int i).const_mul (w.ofLp i)
  have hinter_zero : ∀ w : EuclideanSpace ℝ (Fin n), ∫ ω, ⟪w, δ ω⟫_ℝ ∂μ = 0 := by
    intro w
    let f : Fin n → Ω → ℝ := fun i ω ↦ w.ofLp i * (δ ω).ofLp i
    have heq : (fun ω ↦ ⟪w, δ ω⟫_ℝ) = fun ω ↦ ∑ i ∈ Finset.univ, f i ω := by
      ext ω; simp [f, PiLp.inner_apply, mul_comm]
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (f i) μ :=
      fun i _ ↦ (hδ_int i).const_mul (w.ofLp i)
    rw [heq, integral_sum_finset Finset.univ hf]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [f]
    rw [integral_const_mul, hδ_mean i, mul_zero]
  have hnorm_int : Integrable (fun ω ↦ ‖δ ω‖ ^ 2) μ := by
    have heq : (fun ω ↦ ‖δ ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, ((δ ω).ofLp i) ^ 2 := by
      ext ω; simp [EuclideanSpace.norm_sq_eq]
    rw [heq]
    exact integrable_sum_finset Finset.univ fun i _ ↦ (hδ_lp i).integrable_sq
  let c : ℝ := (P y).toReal + augLagrangianSmoothPart h β EM x y z
  let u : EuclideanSpace ℝ (Fin n) := EM.toEuclideanLin x - y
  have hpoint : ∀ ω, (augLagrangian h P β (MBar ω) x y z).toReal =
      c - ⟪z, δ ω⟫_ℝ + β * ⟪u, δ ω⟫_ℝ + (β / 2) * ‖δ ω‖ ^ 2 := by
    intro ω
    rw [toReal_augLagrangian h P β (MBar ω) x y z hbot htop]
    have hsplit : (MBar ω).toEuclideanLin x - y = u + δ ω := by
      have hlin : (MBar ω - EM).toEuclideanLin x =
          (MBar ω).toEuclideanLin x - EM.toEuclideanLin x := by
        rw [map_sub, LinearMap.sub_apply]
      dsimp only [u, δ]
      rw [hlin]
      abel
    have hnsq : ‖u + δ ω‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, δ ω⟫_ℝ + ‖δ ω‖ ^ 2 := norm_add_sq_real u (δ ω)
    simp only [c, augLagrangianSmoothPart_def, EM, hsplit, inner_add_right, hnsq]
    ring
  simp_rw [hpoint]
  rw [toReal_augLagrangian h P β EM x y z hbot htop]
  have hint1 : Integrable (fun ω ↦ c - ⟪z, δ ω⟫_ℝ) μ := (integrable_const c).sub (hinter_int z)
  have hint2 : Integrable (fun ω ↦ β * ⟪u, δ ω⟫_ℝ) μ := (hinter_int u).const_mul β
  have hint12 : Integrable (fun ω ↦ c - ⟪z, δ ω⟫_ℝ + β * ⟪u, δ ω⟫_ℝ) μ := by
    have heq : (fun ω ↦ c - ⟪z, δ ω⟫_ℝ + β * ⟪u, δ ω⟫_ℝ) =
        (fun ω ↦ c - ⟪z, δ ω⟫_ℝ) + fun ω ↦ β * ⟪u, δ ω⟫_ℝ := by
      ext ω; rfl
    rw [heq]
    exact hint1.add hint2
  have hint3 : Integrable (fun ω ↦ (β / 2) * ‖δ ω‖ ^ 2) μ := hnorm_int.const_mul (β / 2)
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_sub (integrable_const c) (hinter_int z), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hinter_zero z, hinter_zero u]
  have herr : ∀ ω, estimatorError μ (MBar ω) M = MBar ω - EM := fun _ ↦ estimatorError_def _ _ _
  simp_rw [herr]
  dsimp only [c]
  ring

/-- Non-commutation of expectation with the Augmented Lagrangian (`main.tex` L886): whenever
$\beta \ne 0$ and $\mathbb{E}[\|\delta(\bar{M}, M) x\|^2] \ne 0$,
$\mathbb{E}[\mathcal{L}_\beta(x, y, z; \bar{M})] \ne \mathcal{L}_\beta(x, y, z; \mathbb{E}[M])$. -/
theorem expected_augLagrangian_ne_of_pos_err {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin n) → EReal) {β : ℝ}
    (MBar M : Ω → Matrix (Fin n) (Fin n) ℝ)
    (x y z : EuclideanSpace ℝ (Fin n))
    (hbot : P y ≠ ⊥) (htop : P y ≠ ⊤)
    (hMBar_lp : ∀ i j, MemLp (fun ω ↦ MBar ω i j) 2 μ)
    (hunbiased : expectedMatrix μ MBar = expectedMatrix μ M)
    (hβ : β ≠ 0)
    (herr : ∫ ω, ‖(estimatorError μ (MBar ω) M).toEuclideanLin x‖ ^ 2 ∂μ ≠ 0) :
    (∫ ω, (augLagrangian h P β (MBar ω) x y z).toReal ∂μ) ≠
      (augLagrangian h P β (expectedMatrix μ M) x y z).toReal := by
  intro heq
  have hbias :=
    expected_augLagrangian_sub_eq μ h P β MBar M x y z hbot htop hMBar_lp hunbiased
  rw [heq, sub_self] at hbias
  exact mul_ne_zero (div_ne_zero hβ two_ne_zero) herr hbias.symm

end VariationalModel

/-! ### 3. Empirical and Global Lipschitz Constants -/

section EmpiricalLipschitz

/-- Extended-real ($\mathbb{R}_{\ge 0}^\infty$) empirical Lipschitz constant of $F : E \to G$ with
respect to a sequence $\{x_t\}_{t \ge 0}$, taking value $0$ if $x_{t+1} = x_t$ for all $t$ and
$+\infty$ if the consecutive secant ratios are unbounded. -/
def eEmpiricalLipschitz {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (F : E → G) (x : ℕ → E) : ℝ≥0∞ :=
  ⨆ (t : ℕ) (_ : x (t + 1) ≠ x t), ENNReal.ofReal (‖F (x (t + 1)) - F (x t)‖ / ‖x (t + 1) - x t‖)

theorem eEmpiricalLipschitz_def {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (F : E → G) (x : ℕ → E) :
    eEmpiricalLipschitz F x = ⨆ (t : ℕ) (_ : x (t + 1) ≠ x t),
      ENNReal.ofReal (‖F (x (t + 1)) - F (x t)‖ / ‖x (t + 1) - x t‖) := by rfl

/-- Real-valued empirical Lipschitz constant $L^e_F(\{x_t\}_{t \ge 0})$. -/
def empiricalLipschitz {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (F : E → G) (x : ℕ → E) : ℝ :=
  (eEmpiricalLipschitz F x).toReal

theorem empiricalLipschitz_def {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (F : E → G) (x : ℕ → E) :
    empiricalLipschitz F x = (eEmpiricalLipschitz F x).toReal := by rfl

/-- Extended-real global Lipschitz constant $L_F = \sup_{u \ne v} \|F(u) - F(v)\| / \|u - v\|$. -/
def eGlobalLipschitz {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (F : E → G) : ℝ≥0∞ :=
  ⨆ (u : E) (v : E) (_ : u ≠ v), ENNReal.ofReal (‖F u - F v‖ / ‖u - v‖)

theorem eGlobalLipschitz_def {E G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (F : E → G) :
    eGlobalLipschitz F =
      ⨆ (u : E) (v : E) (_ : u ≠ v), ENNReal.ofReal (‖F u - F v‖ / ‖u - v‖) := by rfl

@[simp]
theorem empiricalLipschitz_nonneg {E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] (F : E → G) (x : ℕ → E) :
    0 ≤ empiricalLipschitz F x := by
  rw [empiricalLipschitz_def]
  exact ENNReal.toReal_nonneg

/-- When $x_{t+1} = x_t$ for all $t$, the empirical Lipschitz constant is $0$. -/
theorem eEmpiricalLipschitz_eq_zero_of_const_step {E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] (F : E → G) {x : ℕ → E} (hconst : ∀ t, x (t + 1) = x t) :
    eEmpiricalLipschitz F x = 0 := by
  simp [eEmpiricalLipschitz_def, hconst]

/-- Real empirical Lipschitz constant vanishes on constant-step sequences. -/
theorem empiricalLipschitz_eq_zero_of_const_step {E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] (F : E → G) {x : ℕ → E} (hconst : ∀ t, x (t + 1) = x t) :
    empiricalLipschitz F x = 0 := by
  simp [empiricalLipschitz_def, eEmpiricalLipschitz_eq_zero_of_const_step F hconst]

/-- Secant bound $\|F(x_{t+1}) - F(x_t)\| \le L^e_F(\{x_k\}) \|x_{t+1} - x_t\|$ whenever
`eEmpiricalLipschitz F x ≠ ⊤`. -/
theorem norm_sub_le_empiricalLipschitz_mul {E G : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup G] (F : E → G) {x : ℕ → E} (hfin : eEmpiricalLipschitz F x ≠ ⊤)
    (t : ℕ) :
    ‖F (x (t + 1)) - F (x t)‖ ≤ empiricalLipschitz F x * ‖x (t + 1) - x t‖ := by
  by_cases hne : x (t + 1) = x t
  · simp [hne]
  · have hpos : 0 < ‖x (t + 1) - x t‖ := norm_sub_pos_iff.mpr hne
    have hle : ENNReal.ofReal (‖F (x (t + 1)) - F (x t)‖ / ‖x (t + 1) - x t‖) ≤
        eEmpiricalLipschitz F x := by
      rw [eEmpiricalLipschitz_def]
      exact le_iSup₂ (f := fun (k : ℕ) (_ : x (k + 1) ≠ x k) ↦
        ENNReal.ofReal (‖F (x (k + 1)) - F (x k)‖ / ‖x (k + 1) - x k‖)) t hne
    have hreal : ‖F (x (t + 1)) - F (x t)‖ / ‖x (t + 1) - x t‖ ≤ empiricalLipschitz F x := by
      rw [empiricalLipschitz_def, ← ENNReal.ofReal_le_iff_le_toReal hfin]
      exact hle
    exact (div_le_iff₀ hpos).mp hreal

/-- Upper bound `eEmpiricalLipschitz F x ≤ ENNReal.ofReal C` from a uniform secant bound $C \ge 0$.
-/
theorem eEmpiricalLipschitz_le_of_bound {E G : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup G] {F : E → G} {x : ℕ → E} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, ‖F (x (t + 1)) - F (x t)‖ ≤ C * ‖x (t + 1) - x t‖) :
    eEmpiricalLipschitz F x ≤ ENNReal.ofReal C ∧ empiricalLipschitz F x ≤ C := by
  have he : eEmpiricalLipschitz F x ≤ ENNReal.ofReal C := by
    rw [eEmpiricalLipschitz_def]
    refine iSup₂_le fun t hne ↦ ENNReal.ofReal_le_ofReal ?_
    exact (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mpr (hb t)
  refine ⟨he, ?_⟩
  rw [empiricalLipschitz_def, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he

end EmpiricalLipschitz

/-! ### 4. Standing and Regime Assumptions -/

section Assumptions

/-- Sub-Gaussian random variable predicate ($\exists K > 0,\; \mathbb{E}[\exp(X^2 / K)] \le 2$ with
integrability), linked to `ProbabilityTheory.MemOrliczPsi 2` in `Sampling.lean`. -/
def IsSubgaussianRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  AEStronglyMeasurable X μ ∧
    ∃ K > (0 : ℝ), Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / K) ∂μ ≤ 2

theorem isSubgaussianRV_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    IsSubgaussianRV μ X = (AEStronglyMeasurable X μ ∧
      ∃ K > (0 : ℝ), Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K)) μ ∧
        ∫ ω, Real.exp (X ω ^ 2 / K) ∂μ ≤ 2) := by rfl

@[simp, grind =]
theorem isSubgaussianRV_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} :
    IsSubgaussianRV μ X ↔ AEStronglyMeasurable X μ ∧
      ∃ K > (0 : ℝ), Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K)) μ ∧
        ∫ ω, Real.exp (X ω ^ 2 / K) ∂μ ≤ 2 := by rfl

/-- Sub-Gaussian $\psi_2$-Orlicz norm $\|X\|_{\psi_2}$, canonically defined as
`ProbabilityTheory.psiOrliczNorm 2 X μ`. -/
def subgaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.psiOrliczNorm 2 X μ

theorem subgaussianPsi2Norm_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    subgaussianPsi2Norm μ X = ProbabilityTheory.psiOrliczNorm 2 X μ := by rfl

/-- Blanket assumption `\label{assum:1}`: $\mathbb{E}[M]$ is surjective and every entry of $M$ has
finite second moment (hence bounded variance). -/
def HasSurjectiveBoundedVar {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (M : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Function.Surjective (expectedMatrix μ M).toEuclideanLin ∧
    ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ M ω i j) 2 μ

theorem hasSurjectiveBoundedVar_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (M : Ω → Matrix (Fin m) (Fin n) ℝ) :
    HasSurjectiveBoundedVar μ M = (Function.Surjective (expectedMatrix μ M).toEuclideanLin ∧
      ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ M ω i j) 2 μ) := by rfl

@[simp, grind =]
theorem hasSurjectiveBoundedVar_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {μ : Measure Ω} {M : Ω → Matrix (Fin m) (Fin n) ℝ} :
    HasSurjectiveBoundedVar μ M ↔ Function.Surjective (expectedMatrix μ M).toEuclideanLin ∧
      ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ M ω i j) 2 μ := by rfl

/-- Blanket assumption `\label{corollary:1}`: the square expected matrix $\mathbb{E}[M]$ has full
rank, i.e., $\sigma = \lambda_{\min}(\mathbb{E}[M]^T \mathbb{E}[M]) > 0$. -/
def HasFullRankExpectation {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (μ : Measure Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < gramMinEig (expectedMatrix μ M)

theorem hasFullRankExpectation_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (μ : Measure Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ) :
    HasFullRankExpectation μ M = (0 < gramMinEig (expectedMatrix μ M)) := by rfl

@[simp, grind =]
theorem hasFullRankExpectation_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {μ : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ} :
    HasFullRankExpectation μ M ↔ 0 < gramMinEig (expectedMatrix μ M) := by rfl

/-- Blanket assumption `\label{assum:2}` (pathwise at $\omega$): the primal-dual sequence
$\{(x_t, y_t, z_t)\}_{t \ge 0}$ is bounded in
$\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}^n$. -/
def IsBoundedTrajectory {n : ℕ}
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Bornology.IsBounded (Set.range fun t : ℕ ↦ (x t, y t, z t))

theorem isBoundedTrajectory_def {n : ℕ} (x y z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsBoundedTrajectory x y z =
      Bornology.IsBounded (Set.range fun t : ℕ ↦ (x t, y t, z t)) := by rfl

@[simp, grind =]
theorem isBoundedTrajectory_iff {n : ℕ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsBoundedTrajectory x y z ↔
      Bornology.IsBounded (Set.range fun t : ℕ ↦ (x t, y t, z t)) := by rfl

/-- Equivalent norm-bound characterization of `IsBoundedTrajectory`. -/
theorem isBoundedTrajectory_iff_exists_bound {n : ℕ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsBoundedTrajectory x y z ↔
      ∃ D > (0 : ℝ), ∀ t : ℕ, ‖x t‖ ≤ D ∧ ‖y t‖ ≤ D ∧ ‖z t‖ ≤ D := by
  rw [isBoundedTrajectory_iff, Metric.isBounded_range_iff]
  constructor
  · rintro ⟨R, hR⟩
    let D : ℝ := max 1 (R + max ‖x 0‖ (max ‖y 0‖ ‖z 0‖))
    refine ⟨D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ↦ ?_⟩
    have hd := hR 0 t
    rw [Prod.dist_eq, Prod.dist_eq] at hd
    have hx : dist (x 0) (x t) ≤ R := (le_max_left _ _).trans hd
    have hy : dist (y 0) (y t) ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
    have hz : dist (z 0) (z t) ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
    have hx' : ‖x t‖ ≤ R + ‖x 0‖ := by
      have h1 := norm_sub_rev (x 0) (x t)
      have h2 := norm_le_insert' (x t) (x 0)
      rw [dist_eq_norm] at hx
      linarith
    have hy' : ‖y t‖ ≤ R + ‖y 0‖ := by
      have h1 := norm_sub_rev (y 0) (y t)
      have h2 := norm_le_insert' (y t) (y 0)
      rw [dist_eq_norm] at hy
      linarith
    have hz' : ‖z t‖ ≤ R + ‖z 0‖ := by
      have h1 := norm_sub_rev (z 0) (z t)
      have h2 := norm_le_insert' (z t) (z 0)
      rw [dist_eq_norm] at hz
      linarith
    refine ⟨hx'.trans ((add_le_add_right (le_max_left _ _) R).trans (le_max_right _ _)),
      hy'.trans ((add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) R).trans
        (le_max_right _ _)),
      hz'.trans ((add_le_add_right ((le_max_right _ _).trans (le_max_right _ _)) R).trans
        (le_max_right _ _))⟩
  · rintro ⟨D, _, hD⟩
    refine ⟨2 * D, fun s t ↦ ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · calc dist (x s) (x t) = ‖x s - x t‖ := dist_eq_norm _ _
        _ ≤ ‖x s‖ + ‖x t‖ := norm_sub_le _ _
        _ ≤ D + D := add_le_add (hD s).1 (hD t).1
        _ = 2 * D := by ring
    · calc dist (y s) (y t) = ‖y s - y t‖ := dist_eq_norm _ _
        _ ≤ ‖y s‖ + ‖y t‖ := norm_sub_le _ _
        _ ≤ D + D := add_le_add (hD s).2.1 (hD t).2.1
        _ = 2 * D := by ring
    · calc dist (z s) (z t) = ‖z s - y t + (y t - z t)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ = ‖z s - z t‖ := by congr 1; abel
        _ ≤ ‖z s‖ + ‖z t‖ := norm_sub_le _ _
        _ ≤ D + D := add_le_add (hD s).2.2 (hD t).2.2
        _ = 2 * D := by ring

/-- Optional sub-Gaussian matrix-entry assumption `\label{assum:4}`: every matrix entry $M^t_{i,j}$
is sub-Gaussian. -/
def HasSubgaussianEntries {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (t : ℕ) (i j : Fin n), IsSubgaussianRV μ (fun ω ↦ MSeq t ω i j)

theorem hasSubgaussianEntries_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) :
    HasSubgaussianEntries μ MSeq =
      (∀ (t : ℕ) (i j : Fin n), IsSubgaussianRV μ (fun ω ↦ MSeq t ω i j)) := by rfl

@[simp, grind =]
theorem hasSubgaussianEntries_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} :
    HasSubgaussianEntries μ MSeq ↔
      ∀ (t : ℕ) (i j : Fin n), IsSubgaussianRV μ (fun ω ↦ MSeq t ω i j) := by rfl

/-- Bounded-Hessian assumption `\label{bounded_hessian_assumption}`:
$-\gamma I \preceq \nabla^2 h(x) \preceq \gamma I$ in the Loewner semidefinite order for all
$x \in \mathbb{R}^n$. -/
def HasBoundedHessian {n : ℕ} (γ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n),
    (Optimization.hessianMatrix h x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix h x).PosSemidef

theorem hasBoundedHessian_def {n : ℕ} (γ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasBoundedHessian γ h = (∀ x : EuclideanSpace ℝ (Fin n),
      (Optimization.hessianMatrix h x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix h x).PosSemidef) := by rfl

@[simp, grind =]
theorem hasBoundedHessian_iff {n : ℕ} {γ : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasBoundedHessian γ h ↔ ∀ x : EuclideanSpace ℝ (Fin n),
      (Optimization.hessianMatrix h x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix h x).PosSemidef := by rfl

end Assumptions

end Papers.arxiv_2305_01055
