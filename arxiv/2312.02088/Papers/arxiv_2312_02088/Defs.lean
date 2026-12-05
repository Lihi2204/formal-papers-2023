module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Petrov, Nikolai Zamarashkin,
   "Sufficient recovery conditions for noise-buried low rank tensors", arXiv:2312.02088v2,
   https://arxiv.org/abs/2312.02088. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TensorProduct.TtSvd

/-!
# Low-Rank Tensor Filtration and Rank-Two Orthonormal Basis Definitions

This module defines the core mathematical objects of `arXiv:2312.02088v2` (Sections 2, 3, and 4)
inside `namespace Papers.arxiv_2312_02088`:

* Low-rank tensor cones (`IsCone`, `cpLowRankSet`, `tuckerLowRankSet`, `ttLowRankSet`),
  the denoising filtration error functional (`filtrationError`), the approximation hypothesis
  (`SatisfiesApproxHyp`), the $\mathcal{K}$-norm / Gaussian-width supremum (`kNorm`), and the
  rank-two canonical tensor width functional (`rankTwoWidthSup`).
* Two-column Kronecker factor matrices (`IsUnitModeFactors`, `modeFactorMatrix`,
  `kroneckerFactorMatrix`), the two-column spectral condition number (`cond2`), the conditioned
  and unconditioned rank-two orthonormal basis sets (`q2Omega`, `q2Infty`, `q2Set`), and the
  two-dimensional projected Euclidean norm (`projNorm`).

## Main declarations

* `Papers.arxiv_2312_02088.IsCone`, `Papers.arxiv_2312_02088.cpLowRankSet`,
  `Papers.arxiv_2312_02088.tuckerLowRankSet`, `Papers.arxiv_2312_02088.ttLowRankSet`:
  cone condition and canonical, Tucker, and Tensor-Train low-rank tensor sets.
* `Papers.arxiv_2312_02088.filtrationError`, `Papers.arxiv_2312_02088.SatisfiesApproxHyp`,
  `Papers.arxiv_2312_02088.kNorm`, `Papers.arxiv_2312_02088.rankTwoWidthSup`:
  filtration functional, approximation hypothesis, $\mathcal{K}$-norm, and rank-two width supremum.
* `Papers.arxiv_2312_02088.IsUnitModeFactors`, `Papers.arxiv_2312_02088.modeFactorMatrix`,
  `Papers.arxiv_2312_02088.kroneckerFactorMatrix`, `Papers.arxiv_2312_02088.cond2`:
  unit-norm mode factors, mode and full Kronecker two-column matrices $W^{(s)}$ and $W$, and
  spectral condition number $\mathrm{cond}_2$.
* `Papers.arxiv_2312_02088.q2Omega`, `Papers.arxiv_2312_02088.q2Infty`,
  `Papers.arxiv_2312_02088.q2Set`, `Papers.arxiv_2312_02088.projNorm`:
  orthogonal basis sets $\mathcal{Q}_{2,\Omega}$, $\mathcal{Q}_{2,\infty}$,
  $\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$, and projected vector norm $\|Q^* n\|_2$.

## Source correspondence

* `article.tex`, Section 2 (`\label{eq:set}`, `\label{eq:cone}`,
  `\label{eq:objective}`): `cpLowRankSet`, `tuckerLowRankSet`, `ttLowRankSet`, `IsCone`,
  `filtrationError`.
* `article.tex`, Section 3 (`\label{eq:hypo}`, `\label{eq:knorm}`):
  `SatisfiesApproxHyp`, `kNorm`.
* `article.tex`, Section 4 (`\label{eq:target2}`,
  `\label{eq:parrank2}`, `\label{eq:krorth}`, `\label{eq:krcond}`, `\label{lemma:widthtoq}`):
  `rankTwoWidthSup`, `IsUnitModeFactors`, `modeFactorMatrix`, `kroneckerFactorMatrix`, `cond2`,
  `q2Omega`, `q2Infty`, `q2Set`, `projNorm`.
-/

public section

namespace Papers.arxiv_2312_02088

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius Pointwise

/-! ### 1. Low-Rank Tensor Sets, Cone Condition, and Filtration Functional (Sections 2 & 3) -/

section FiltrationDefs

variable {d : ℕ} {m : Fin d → ℕ}

/-- A set of tensors $\mathcal{K} \subseteq \mathbb{R}^{m_1 \times \dots \times m_d}$ satisfies the
cone condition (`\label{eq:cone}`) if it is closed under real scalar multiplication:
$\alpha \in \mathbb{R}, \mathbf{T} \in \mathcal{K} \Rightarrow \alpha \mathbf{T} \in \mathcal{K}$.
-/
def IsCone (K : Set (((s : Fin d) → Fin (m s)) → ℝ)) : Prop :=
  ∀ (α : ℝ) {T : ((s : Fin d) → Fin (m s)) → ℝ}, T ∈ K → α • T ∈ K

theorem isCone_def (K : Set (((s : Fin d) → Fin (m s)) → ℝ)) :
    IsCone K ↔ ∀ (α : ℝ) {T : ((s : Fin d) → Fin (m s)) → ℝ}, T ∈ K → α • T ∈ K := by
  rfl

@[simp] theorem isCone_iff {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} :
    IsCone K ↔ ∀ (α : ℝ) {T : ((s : Fin d) → Fin (m s)) → ℝ}, T ∈ K → α • T ∈ K := by
  rfl

/-- If $\mathcal{K}$ satisfies the cone condition, it is closed under scalar multiplication. -/
theorem IsCone.smul_mem {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K) (α : ℝ)
    {T : ((s : Fin d) → Fin (m s)) → ℝ} (hT : T ∈ K) : α • T ∈ K :=
  hK α hT

/-- If $\mathcal{K}$ satisfies the cone condition, it is closed under negation. -/
theorem IsCone.neg_mem {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K)
    {T : ((s : Fin d) → Fin (m s)) → ℝ} (hT : T ∈ K) : -T ∈ K := by
  simpa only [neg_one_smul] using hK (-1) hT

/-- If $\mathcal{K}$ is a nonempty cone, then $0 \in \mathcal{K}$. -/
theorem IsCone.zero_mem {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K)
    (hne : K.Nonempty) : (0 : ((s : Fin d) → Fin (m s)) → ℝ) ∈ K := by
  rcases hne with ⟨T, hT⟩
  simpa only [zero_smul] using hK 0 hT

/-- If $\mathcal{K}$ satisfies the cone condition, then $\mathcal{K} - \mathcal{K}$ also satisfies
the cone condition. -/
theorem IsCone.sub_self {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K) :
    IsCone (K - K) := by
  intro α T hT
  rcases Set.mem_sub.mp hT with ⟨A, hA, B, hB, rfl⟩
  rw [smul_sub]
  exact Set.sub_mem_sub (hK α hA) (hK α hB)

/-- The set of tensors $\mathcal{K}_{\mathrm{CP}}(R)$ of canonical polyadic (CP) rank at most $R$
(`\label{eq:set}`). -/
def cpLowRankSet (m : Fin d → ℕ) (R : ℕ) : Set (((s : Fin d) → Fin (m s)) → ℝ) :=
  {T | cpRank T ≤ R}

theorem cpLowRankSet_def (m : Fin d → ℕ) (R : ℕ) :
    cpLowRankSet m R = {T | cpRank T ≤ R} := by rfl

@[simp] theorem mem_cpLowRankSet_iff {R : ℕ} {T : ((s : Fin d) → Fin (m s)) → ℝ} :
    T ∈ cpLowRankSet m R ↔ cpRank T ≤ R := by rfl

/-- The zero tensor belongs to $\mathcal{K}_{\mathrm{CP}}(R)$ for every rank bound $R$. -/
theorem zero_mem_cpLowRankSet (m : Fin d → ℕ) (R : ℕ) :
    (0 : ((s : Fin d) → Fin (m s)) → ℝ) ∈ cpLowRankSet m R := by
  simp [cpLowRankSet_def]

/-- The set of tensors $\mathcal{K}_{\mathrm{Tucker}}(R)$ of multilinear (Tucker) rank at most $R$
in every mode (`\label{eq:set}`). -/
def tuckerLowRankSet (m : Fin d → ℕ) (R : ℕ) : Set (((s : Fin d) → Fin (m s)) → ℝ) :=
  {T | ∀ s : Fin d, (modeUnfold s T).rank ≤ R}

theorem tuckerLowRankSet_def (m : Fin d → ℕ) (R : ℕ) :
    tuckerLowRankSet m R = {T | ∀ s : Fin d, (modeUnfold s T).rank ≤ R} := by rfl

@[simp] theorem mem_tuckerLowRankSet_iff {R : ℕ} {T : ((s : Fin d) → Fin (m s)) → ℝ} :
    T ∈ tuckerLowRankSet m R ↔ ∀ s : Fin d, (modeUnfold s T).rank ≤ R := by rfl

/-- The zero tensor belongs to $\mathcal{K}_{\mathrm{Tucker}}(R)$ for every rank bound $R$. -/
theorem zero_mem_tuckerLowRankSet (m : Fin d → ℕ) (R : ℕ) :
    (0 : ((s : Fin d) → Fin (m s)) → ℝ) ∈ tuckerLowRankSet m R := by
  intro s
  have hzero : modeUnfold s (0 : ((j : Fin d) → Fin (m j)) → ℝ) = 0 := by
    ext i rest; rfl
  rw [hzero, Matrix.rank_zero]
  exact Nat.zero_le R

/-- The set of tensors $\mathcal{K}_{\mathrm{TT}}(R)$ of Tensor-Train rank at most $R$ across every
bipartition (`\label{eq:set}`). -/
def ttLowRankSet {d : ℕ} (m : Fin (d + 1) → ℕ) (R : ℕ) :
    Set (((s : Fin (d + 1)) → Fin (m s)) → ℝ) :=
  {T | HasTTRankAtMost T (fun _ ↦ R)}

theorem ttLowRankSet_def {d : ℕ} (m : Fin (d + 1) → ℕ) (R : ℕ) :
    ttLowRankSet m R = {T | HasTTRankAtMost T (fun _ ↦ R)} := by rfl

@[simp] theorem mem_ttLowRankSet_iff {d : ℕ} {m : Fin (d + 1) → ℕ} {R : ℕ}
    {T : ((s : Fin (d + 1)) → Fin (m s)) → ℝ} :
    T ∈ ttLowRankSet m R ↔ HasTTRankAtMost T (fun _ ↦ R) := by rfl

/-- The zero tensor belongs to $\mathcal{K}_{\mathrm{TT}}(R)$ for every rank bound $R$. -/
theorem zero_mem_ttLowRankSet {d : ℕ} (m : Fin (d + 1) → ℕ) (R : ℕ) :
    (0 : ((s : Fin (d + 1)) → Fin (m s)) → ℝ) ∈ ttLowRankSet m R :=
  hasTTRankAtMost_zero (fun _ ↦ R)

/-- The filtration error functional
$\varepsilon_{\mathcal{P}_{\mathcal{K}}}(\mathbf{T}, \mathbf{N}) :=
\|\mathcal{P}_{\mathcal{K}}(\mathbf{T} + \mathbf{N}) - \mathbf{T}\|_F$ (`\label{eq:objective}`). -/
noncomputable def filtrationError
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) : ℝ :=
  frobeniusNorm (P_K (T + N) - T)

theorem filtrationError_def
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) :
    filtrationError P_K T N = frobeniusNorm (P_K (T + N) - T) := by rfl

@[simp] theorem filtrationError_apply
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) :
    filtrationError P_K T N = frobeniusNorm (P_K (T + N) - T) := by rfl

/-- The filtration error functional is always nonnegative. -/
theorem filtrationError_nonneg
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) :
    0 ≤ filtrationError P_K T N :=
  frobeniusNorm_nonneg _

/-- The approximation quality hypothesis (`\label{eq:hypo}`):
$\|\mathcal{P}_{\mathcal{K}}(\tilde{\mathbf{T}}) - \tilde{\mathbf{T}}\|_F \le
\|\mathbf{T} - \tilde{\mathbf{T}}\|_F = \|\mathbf{N}\|_F$, where
$\tilde{\mathbf{T}} = \mathbf{T} + \mathbf{N}$. -/
def SatisfiesApproxHyp
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) : Prop :=
  frobeniusNorm (P_K (T + N) - (T + N)) ≤ frobeniusNorm N

theorem satisfiesApproxHyp_def
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) :
    SatisfiesApproxHyp P_K T N ↔
      frobeniusNorm (P_K (T + N) - (T + N)) ≤ frobeniusNorm N := by rfl

@[simp] theorem satisfiesApproxHyp_iff
    {P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ}
    {T N : ((s : Fin d) → Fin (m s)) → ℝ} :
    SatisfiesApproxHyp P_K T N ↔
      frobeniusNorm (P_K (T + N) - (T + N)) ≤ frobeniusNorm N := by rfl

/-- The $\mathcal{K}$-norm / Gaussian-width functional (`\label{eq:knorm}`):
$\|\mathbf{N}\|_{\mathcal{K}} :=
\sup_{\mathbf{V} \in \mathcal{K} - \mathcal{K},\, \|\mathbf{V}\|_F = 1}
(\mathbf{N}, \mathbf{V})_F$. -/
noncomputable def kNorm (K : Set (((s : Fin d) → Fin (m s)) → ℝ))
    (N : ((s : Fin d) → Fin (m s)) → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner N V}

theorem kNorm_def (K : Set (((s : Fin d) → Fin (m s)) → ℝ))
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm K N = sSup {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner N V} := by
  rfl

/-- The target rank-two directional width supremum (`\label{eq:target2}`):
$\sup_{\mathrm{rank}(\mathbf{V}) \le 2,\, \|\mathbf{V}\|_F = 1} (\mathbf{N}, \mathbf{V})_F$. -/
noncomputable def rankTwoWidthSup (N : ((s : Fin d) → Fin (m s)) → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ V : ((s : Fin d) → Fin (m s)) → ℝ,
    cpRank V ≤ 2 ∧ frobeniusNorm V = 1 ∧ x = frobeniusInner N V}

theorem rankTwoWidthSup_def (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    rankTwoWidthSup N =
      sSup {x : ℝ | ∃ V : ((s : Fin d) → Fin (m s)) → ℝ,
        cpRank V ≤ 2 ∧ frobeniusNorm V = 1 ∧ x = frobeniusInner N V} := by rfl

end FiltrationDefs

/-! ### 2. Rank-Two Kronecker Factors, Condition Number, and Basis Sets (Section 4) -/

section RankTwoBasisDefs

variable {d : ℕ} {m : Fin d → ℕ}

/-- A mode-indexed family of factor vectors $w = (w^{(s)})_{s=1}^d$ consists of unit-norm vectors
if $\|w^{(s)}\|_2^2 = (w^{(s)}, w^{(s)})_2 = 1$ for every mode $s$ (`\label{eq:parrank2}`). -/
def IsUnitModeFactors (w : (s : Fin d) → Fin (m s) → ℝ) : Prop :=
  ∀ s : Fin d, dotProduct (w s) (w s) = 1

theorem isUnitModeFactors_def (w : (s : Fin d) → Fin (m s) → ℝ) :
    IsUnitModeFactors w ↔ ∀ s : Fin d, dotProduct (w s) (w s) = 1 := by rfl

@[simp] theorem isUnitModeFactors_iff {w : (s : Fin d) → Fin (m s) → ℝ} :
    IsUnitModeFactors w ↔ ∀ s : Fin d, dotProduct (w s) (w s) = 1 := by rfl

/-- Every mode factor of a `IsUnitModeFactors` family has unit dot-product with itself. -/
theorem IsUnitModeFactors.dotProduct_self {w : (s : Fin d) → Fin (m s) → ℝ}
    (hw : IsUnitModeFactors w) (s : Fin d) : dotProduct (w s) (w s) = 1 :=
  hw s

/-- The iterated Kronecker vector $w = \bigotimes_{s=1}^d w^{(s)}$ of unit mode factors has unit
Euclidean dot product $w \cdot w = 1$. -/
theorem IsUnitModeFactors.dotProduct_iteratedKroneckerVec_self {w : (s : Fin d) → Fin (m s) → ℝ}
    (hw : IsUnitModeFactors w) :
    dotProduct (iteratedKroneckerVec w) (iteratedKroneckerVec w) = 1 := by
  rw [dotProduct_iteratedKroneckerVec]
  exact Finset.prod_eq_one fun s _ ↦ hw s

/-- The rank-one outer product $\bigotimes_{s=1}^d w^{(s)}$ of unit mode factors has unit Frobenius
norm. -/
theorem IsUnitModeFactors.frobeniusNorm_outerProd {w : (s : Fin d) → Fin (m s) → ℝ}
    (hw : IsUnitModeFactors w) :
    frobeniusNorm (outerProd w) = 1 := by
  rw [Matrix.frobeniusNorm_outerProd]
  exact Finset.prod_eq_one fun s _ ↦ by rw [hw s, Real.sqrt_one]

/-- The two-column mode-$s$ factor matrix $W^{(s)} = \begin{bmatrix} w_1^{(s)} & w_2^{(s)}
\end{bmatrix} \in \mathbb{R}^{m_s \times 2}$ (`\label{eq:parrank2}`). -/
def modeFactorMatrix (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (s : Fin d) :
    Matrix (Fin (m s)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then w₁ s i else w₂ s i

theorem modeFactorMatrix_def (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (s : Fin d) :
    modeFactorMatrix w₁ w₂ s = Matrix.of fun i j ↦ if j = 0 then w₁ s i else w₂ s i := by rfl

@[simp] theorem modeFactorMatrix_apply_zero (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (s : Fin d)
    (i : Fin (m s)) : modeFactorMatrix w₁ w₂ s i 0 = w₁ s i := by rfl

@[simp] theorem modeFactorMatrix_apply_one (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (s : Fin d)
    (i : Fin (m s)) : modeFactorMatrix w₁ w₂ s i 1 = w₂ s i := by rfl

/-- The full two-column Kronecker factor matrix $W = \begin{bmatrix} w_1 & w_2 \end{bmatrix} \in
\mathbb{R}^{(\prod_{s=1}^d m_s) \times 2}$, where $w_j = \bigotimes_{s=1}^d w_j^{(s)}$
(`\label{eq:parrank2}`, `\label{eq:krorth}`). -/
def kroneckerFactorMatrix (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    Matrix (Fin (∏ s, m s)) (Fin 2) ℝ :=
  Matrix.of fun p j ↦
    if j = 0 then iteratedKroneckerVec w₁ p else iteratedKroneckerVec w₂ p

theorem kroneckerFactorMatrix_def (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    kroneckerFactorMatrix w₁ w₂ =
      Matrix.of fun p j ↦
        if j = 0 then iteratedKroneckerVec w₁ p else iteratedKroneckerVec w₂ p := by rfl

@[simp] theorem kroneckerFactorMatrix_apply_zero (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ)
    (p : Fin (∏ s, m s)) :
    kroneckerFactorMatrix w₁ w₂ p 0 = iteratedKroneckerVec w₁ p := by rfl

@[simp] theorem kroneckerFactorMatrix_apply_one (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ)
    (p : Fin (∏ s, m s)) :
    kroneckerFactorMatrix w₁ w₂ p 1 = iteratedKroneckerVec w₂ p := by rfl

/-- Matrix-vector product $W \alpha = \alpha_0 w_1 + \alpha_1 w_2$ (`\label{eq:parrank2}`). -/
theorem kroneckerFactorMatrix_mulVec (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (α : Fin 2 → ℝ) :
    kroneckerFactorMatrix w₁ w₂ *ᵥ α =
      α 0 • iteratedKroneckerVec w₁ + α 1 • iteratedKroneckerVec w₂ := by
  ext p
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kroneckerFactorMatrix_def, mul_comm]

/-- The spectral ($2$-norm) condition number $\mathrm{cond}_2(A) := \sigma_1(A) / \sigma_2(A)$ of a
two-column matrix $A \in \mathbb{R}^{M \times 2}$ (`\label{eq:krcond}`, `\label{lemma:cond}`). -/
noncomputable def cond2 {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℝ) : ℝ :=
  A.singularValue 0 / A.singularValue 1

theorem cond2_def {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℝ) :
    cond2 A = A.singularValue 0 / A.singularValue 1 := by rfl

/-- The spectral condition number of any two-column matrix is nonnegative. -/
theorem cond2_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin 2) ℝ) : 0 ≤ cond2 A :=
  div_nonneg (A.singularValue_nonneg 0) (A.singularValue_nonneg 1)

/-- When $\sigma_2(A) > 0$, $\mathrm{cond}_2(A) \ge 1$. -/
theorem one_le_cond2_of_singularValue_one_pos {M : ℕ} {A : Matrix (Fin M) (Fin 2) ℝ}
    (hpos : 0 < A.singularValue 1) : 1 ≤ cond2 A :=
  (one_le_div hpos).mpr (A.singularValue_antitone (by decide : (0 : ℕ) ≤ 1))

/-- The set $\mathcal{Q}_{2,\Omega}$ of orthonormal bases
$Q \in \mathbb{R}^{(\prod_s m_s) \times 2}$ (`Q^* Q = I_2`) of full-rank two-column Kronecker
factor matrices $W = Q R$ with $\mathrm{cond}_2(W) \le \Omega$
(`\label{eq:krorth}`, `\label{eq:krcond}`). -/
def q2Omega (m : Fin d → ℕ) (Ω : ℝ) : Set (Matrix (Fin (∏ s, m s)) (Fin 2) ℝ) :=
  {Q | Q.IsOrthonormalCols ∧
    ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
      kroneckerFactorMatrix w₁ w₂ = Q * R ∧
      0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 ∧
      cond2 (kroneckerFactorMatrix w₁ w₂) ≤ Ω}

theorem q2Omega_def (m : Fin d → ℕ) (Ω : ℝ) :
    q2Omega m Ω =
      {Q | Q.IsOrthonormalCols ∧
        ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
          IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
          kroneckerFactorMatrix w₁ w₂ = Q * R ∧
          0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 ∧
          cond2 (kroneckerFactorMatrix w₁ w₂) ≤ Ω} := by rfl

@[simp] theorem mem_q2Omega_iff {Ω : ℝ} {Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ} :
    Q ∈ q2Omega m Ω ↔
      Q.IsOrthonormalCols ∧
      ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
        kroneckerFactorMatrix w₁ w₂ = Q * R ∧
        0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 ∧
        cond2 (kroneckerFactorMatrix w₁ w₂) ≤ Ω := by rfl

/-- The set $\mathcal{Q}_{2,\infty}$ of orthonormal bases
$Q \in \mathbb{R}^{(\prod_s m_s) \times 2}$ (`Q^* Q = I_2`) of full-rank two-column Kronecker
factor matrices $W = Q R$ without a condition number bound
(`\label{eq:krorth}`, `article.tex:241`). -/
def q2Infty (m : Fin d → ℕ) : Set (Matrix (Fin (∏ s, m s)) (Fin 2) ℝ) :=
  {Q | Q.IsOrthonormalCols ∧
    ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
      kroneckerFactorMatrix w₁ w₂ = Q * R ∧
      0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1}

theorem q2Infty_def (m : Fin d → ℕ) :
    q2Infty m =
      {Q | Q.IsOrthonormalCols ∧
        ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
          IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
          kroneckerFactorMatrix w₁ w₂ = Q * R ∧
          0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1} := by rfl

@[simp] theorem mem_q2Infty_iff {Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ} :
    Q ∈ q2Infty m ↔
      Q.IsOrthonormalCols ∧
      ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
        kroneckerFactorMatrix w₁ w₂ = Q * R ∧
        0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 := by rfl

/-- The closure $\mathcal{Q}_2 := \overline{\mathcal{Q}_{2,\infty}}$ of the set of rank-two
Kronecker orthonormal bases (`article.tex:241`). -/
def q2Set (m : Fin d → ℕ) : Set (Matrix (Fin (∏ s, m s)) (Fin 2) ℝ) :=
  closure (q2Infty m)

theorem q2Set_def (m : Fin d → ℕ) : q2Set m = closure (q2Infty m) := by rfl

/-- Monotonicity of $\mathcal{Q}_{2,\Omega}$ in the condition number bound $\Omega$. -/
theorem q2Omega_mono {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≤ Ω₂) :
    q2Omega m Ω₁ ⊆ q2Omega m Ω₂ := by
  rintro Q ⟨hQ, w₁, w₂, R, hw₁, hw₂, hW, hpos, hcond⟩
  exact ⟨hQ, w₁, w₂, R, hw₁, hw₂, hW, hpos, hcond.trans hΩ⟩

/-- Every $\mathcal{Q}_{2,\Omega}$ is contained in $\mathcal{Q}_{2,\infty}$. -/
theorem q2Omega_subset_q2Infty (Ω : ℝ) : q2Omega m Ω ⊆ q2Infty m := by
  rintro Q ⟨hQ, w₁, w₂, R, hw₁, hw₂, hW, hpos, -⟩
  exact ⟨hQ, w₁, w₂, R, hw₁, hw₂, hW, hpos⟩

/-- $\mathcal{Q}_{2,\infty}$ is contained in its closure $\mathcal{Q}_2$. -/
theorem q2Infty_subset_q2Set : q2Infty m ⊆ q2Set m :=
  subset_closure

/-- Every $\mathcal{Q}_{2,\Omega}$ is contained in $\mathcal{Q}_2$. -/
theorem q2Omega_subset_q2Set (Ω : ℝ) : q2Omega m Ω ⊆ q2Set m :=
  (q2Omega_subset_q2Infty Ω).trans q2Infty_subset_q2Set

/-- $\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$ is closed. -/
theorem isClosed_q2Set : IsClosed (q2Set m) :=
  isClosed_closure

/-- Every matrix $Q \in \mathcal{Q}_2$ has orthonormal columns ($Q^T Q = I_2$). -/
theorem isOrthonormalCols_of_mem_q2Set {Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ}
    (hQ : Q ∈ q2Set m) : Q.IsOrthonormalCols := by
  have hclosed : IsClosed {A : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ | A.IsOrthonormalCols} := by
    simp only [isOrthonormalCols_iff]
    exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hsub : q2Infty m ⊆ {A : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ | A.IsOrthonormalCols} :=
    fun A hA ↦ (mem_q2Infty_iff.mp hA).1
  exact closure_minimal hsub hclosed hQ

/-- The projected two-dimensional Euclidean norm $\|Q^* n\|_2$ for $Q \in \mathbb{R}^{M \times 2}$
and $n \in \mathbb{R}^M$ (`\label{lemma:widthtoq}`). -/
noncomputable def projNorm {M : ℕ} (Q : Matrix (Fin M) (Fin 2) ℝ) (n : Fin M → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Qᵀ *ᵥ n)‖

theorem projNorm_def {M : ℕ} (Q : Matrix (Fin M) (Fin 2) ℝ) (n : Fin M → ℝ) :
    projNorm Q n = ‖WithLp.toLp 2 (Qᵀ *ᵥ n)‖ := by rfl

@[simp] theorem projNorm_apply {M : ℕ} (Q : Matrix (Fin M) (Fin 2) ℝ) (n : Fin M → ℝ) :
    projNorm Q n = ‖WithLp.toLp 2 (Qᵀ *ᵥ n)‖ := by rfl

/-- `projNorm Q n` is always nonnegative. -/
theorem projNorm_nonneg {M : ℕ} (Q : Matrix (Fin M) (Fin 2) ℝ) (n : Fin M → ℝ) :
    0 ≤ projNorm Q n :=
  norm_nonneg _

/-- Squared projected norm expansion: $\|Q^T n\|_2^2 = ((Q^T n)_0)^2 + ((Q^T n)_1)^2$. -/
theorem sq_projNorm_eq {M : ℕ} (Q : Matrix (Fin M) (Fin 2) ℝ) (n : Fin M → ℝ) :
    projNorm Q n ^ 2 = ((Qᵀ *ᵥ n) 0) ^ 2 + ((Qᵀ *ᵥ n) 1) ^ 2 := by
  rw [projNorm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Continuity of $Q \mapsto \|Q^T n\|_2$ for fixed $n \in \mathbb{R}^M$. -/
theorem continuous_projNorm {M : ℕ} (n : Fin M → ℝ) :
    Continuous (fun Q : Matrix (Fin M) (Fin 2) ℝ ↦ projNorm Q n) := by
  have h1 : Continuous (fun Q : Matrix (Fin M) (Fin 2) ℝ ↦ Qᵀ *ᵥ n) :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp h1)

/-- For $Q$ with orthonormal columns ($Q^T Q = I_2$), $\|Q^T n\|_2 = \|Q Q^T n\|_2$. -/
theorem projNorm_eq_norm_proj_mulVec {M : ℕ} {Q : Matrix (Fin M) (Fin 2) ℝ}
    (hQ : Q.IsOrthonormalCols) (n : Fin M → ℝ) :
    projNorm Q n = ‖WithLp.toLp 2 ((Q * Qᵀ) *ᵥ n)‖ := by
  refine (sq_eq_sq₀ (projNorm_nonneg Q n) (norm_nonneg _)).mp ?_
  rw [projNorm_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hQ' : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp hQ
  change dotProduct (Qᵀ *ᵥ n) (Qᵀ *ᵥ n) = dotProduct ((Q * Qᵀ) *ᵥ n) ((Q * Qᵀ) *ᵥ n)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (Q *ᵥ (Qᵀ *ᵥ n)) Q (Qᵀ *ᵥ n),
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]

/-- Perturbation bound for projected norms: for $Q_1, Q_2$ with orthonormal columns,
$|\|Q_1^T n\|_2 - \|Q_2^T n\|_2| \le \|Q_1 Q_1^T - Q_2 Q_2^T\|_2 \|n\|_2$. -/
theorem abs_projNorm_sub_le_spectralNorm_mul {M : ℕ} {Q₁ Q₂ : Matrix (Fin M) (Fin 2) ℝ}
    (hQ₁ : Q₁.IsOrthonormalCols) (hQ₂ : Q₂.IsOrthonormalCols) (n : Fin M → ℝ) :
    |projNorm Q₁ n - projNorm Q₂ n| ≤
      spectralNorm (Q₁ * Q₁ᵀ - Q₂ * Q₂ᵀ) * ‖WithLp.toLp 2 n‖ := by
  rw [projNorm_eq_norm_proj_mulVec hQ₁, projNorm_eq_norm_proj_mulVec hQ₂]
  have hdiff : WithLp.toLp 2 ((Q₁ * Q₁ᵀ) *ᵥ n) - WithLp.toLp 2 ((Q₂ * Q₂ᵀ) *ᵥ n) =
      (Q₁ * Q₁ᵀ - Q₂ * Q₂ᵀ).toEuclideanLin (WithLp.toLp 2 n) := by
    ext i
    exact (congrFun (Matrix.sub_mulVec (Q₁ * Q₁ᵀ) (Q₂ * Q₂ᵀ) n) i).symm
  calc |‖WithLp.toLp 2 ((Q₁ * Q₁ᵀ) *ᵥ n)‖ - ‖WithLp.toLp 2 ((Q₂ * Q₂ᵀ) *ᵥ n)‖|
      ≤ ‖WithLp.toLp 2 ((Q₁ * Q₁ᵀ) *ᵥ n) - WithLp.toLp 2 ((Q₂ * Q₂ᵀ) *ᵥ n)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖(Q₁ * Q₁ᵀ - Q₂ * Q₂ᵀ).toEuclideanLin (WithLp.toLp 2 n)‖ := by rw [hdiff]
    _ ≤ spectralNorm (Q₁ * Q₁ᵀ - Q₂ * Q₂ᵀ) * ‖WithLp.toLp 2 n‖ :=
        norm_toEuclideanLin_le_spectralNorm _ _

end RankTwoBasisDefs

end Papers.arxiv_2312_02088
