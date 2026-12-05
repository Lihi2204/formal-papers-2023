/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GershgorinRadius
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.MMatrixSchur
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Rate Constant Matrices, Detailed Balance Master Equations, and QSSA Schur Complements

Formalizes the foundational framework of Markovian kinetic master equations `ẋ(t) = K x(t)` with
detailed balance (`K_{ij} π_j = K_{ji} π_i`) and quasi-steady-state approximation (QSSA):

1. **Rate constant matrices & graph Laplacian (`§2.1`)**: `IsRateConstantMatrix`, equivalence
   `1ᵀ K = 0 ↔ K π = 0` under `π`-self-adjointness, `Kᵀ.IsMarkovGenerator`, the weighted graph
   Laplacian `L = -K Π` and inverse `K = -L Π⁻¹`, symmetry, Z-matrix and PSD structure, and exact
   edge-difference quadratic forms.
2. **Spectrum & M-matrix structure (`§2.1`)**: `π`-negative semidefiniteness, Gershgorin disc
   localization `2 K_{kk} ≤ μ ≤ 0`, `0 ∈ spectrum ℝ K`, M-matrix structure of `-K`, entrywise
   nonpositivity `K_{SS}⁻¹ ≤ O` for nonsingular principal blocks, and almost non-singular M-matrix
   subblock invertibility.
3. **Master equation semigroup (`§2.2`, `prop:solution`)**: ODE derivative `HasDerivAt`, semigroup
   properties `(E1)`–`(E3)`, invariance of the probability simplex `Δ_n` and stationary state `π`,
   linearity (`exp_smul_mulVec_linear`), `π`-Loewner bounds `0 ⪯_π exp(t K) ⪯_π I`, and
   `spectrum ℝ (exp (t K)) ⊆ [0, 1]`.
4. **QSSA & Schur complement (`§2.3`, `def:slow-space`)**: the QSSA algebraic subspace `W`,
   elimination formula `y_S = -K_{SS}⁻¹ K_{ST} y_T`, closure of `IsRateConstantMatrix` for the
   Schur complement `D = K_{TT} - K_{TS} K_{SS}⁻¹ K_{ST}` under `normalizedSubweight π Sᶜ`, and
   iterated QSSA associativity.
5. **Canonical ensemble (`§1`, `eq:canonical`) & concrete witness**: Boltzmann stationary
   distribution, Arrhenius/Eyring canonical rate matrix, and a concrete `Fin 3` witness.

## Source correspondence & formalization notes

Formalizes `main.tex` (§1 , ,
; §2.1 ; §2.2
, ; §2.3
, ; §4.3 ):
* `main.tex:1067,1071` writes `aᵀ L a = (1/2) ∑_{i ≠ j} L_{ij} (a_i - a_j)^2` and
  `⟨a, K a⟩_π = -(1/2) ∑_{i ≠ j} L_{ij} (a_i/π_i - a_j/π_j)^2`; because `L = -K Π` has
  nonpositive off-diagonal entries `L_{ij} ≤ 0`, the true signs are opposite and formalized in
  `IsRateConstantMatrix.graphLaplacian_quadratic` and
  `IsRateConstantMatrix.piInner_mulVec_eq_half_sum_graphLaplacian`.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace
namespace Papers.arxiv_2312_05470

private lemma diag_mul_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι → ℝ}
    (h : ∀ i, u i * v i = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ u i * v i) = fun _ ↦ 1 from funext h,
    Matrix.diagonal_one]

/-! ### 1. Rate Constant Matrices and Weighted Graph Laplacian (`§2.1`) -/

section RateConstantMatrixCore

/-- Normalized sub-distribution `π_T / (1ᵀ π_T)` on a subset `T : Finset ι` (`main.tex:306`). -/
def normalizedSubweight {ι : Type*} (π : ι → ℝ) (T : Finset ι) (j : T) : ℝ :=
  π j.1 / ∑ k : T, π k.1
/-- Definitional expansion of `normalizedSubweight`. -/
theorem normalizedSubweight_def {ι : Type*} (π : ι → ℝ) (T : Finset ι) (j : T) :
    normalizedSubweight π T j = π j.1 / ∑ k : T, π k.1 := by rfl
/-- Positivity of `normalizedSubweight π T` on nonempty `T` when `π > 0`. -/
theorem normalizedSubweight_pos {ι : Type*} {T : Finset ι} [Nonempty T] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (j : T) : 0 < normalizedSubweight π T j :=
  div_pos (hπ j.1) (Finset.sum_pos (fun k _ ↦ hπ k.1) Finset.univ_nonempty)
/-- `normalizedSubweight π T` sums to `1` on nonempty `T` when `π > 0`. -/
theorem sum_normalizedSubweight_eq_one {ι : Type*} {T : Finset ι} [Nonempty T] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) : ∑ j : T, normalizedSubweight π T j = 1 := by
  have hsum : 0 < ∑ k : T, π k.1 := Finset.sum_pos (fun k _ ↦ hπ k.1) Finset.univ_nonempty
  simp only [normalizedSubweight_def, ← Finset.sum_div]; exact div_self hsum.ne'

variable {ι : Type*} [Fintype ι]

/-- A square real matrix `K` is a **rate constant matrix** with stationary distribution `π` if
`(RCM1)` `K` is Metzler (`K i j ≥ 0` for `i ≠ j`), `(RCM2)` column sums vanish (`1ᵀ K = 0`), and
`(RCM3)` `π ∈ Δ_n^∘` (`π i > 0`, `∑ i, π i = 1`) satisfies detailed balance
`K i j * π j = π i * K j i`. -/
def IsRateConstantMatrix (K : Matrix ι ι ℝ) (π : ι → ℝ) : Prop :=
  K.IsMetzler ∧ (∀ j : ι, ∑ i : ι, K i j = 0) ∧
    (∀ i : ι, 0 < π i) ∧ (∑ i : ι, π i = 1) ∧ IsPiSelfAdjoint π K
/-- Definitional expansion of `IsRateConstantMatrix`. -/
theorem isRateConstantMatrix_def (K : Matrix ι ι ℝ) (π : ι → ℝ) :
    IsRateConstantMatrix K π ↔ K.IsMetzler ∧ (∀ j : ι, ∑ i : ι, K i j = 0) ∧
      (∀ i : ι, 0 < π i) ∧ (∑ i : ι, π i = 1) ∧ IsPiSelfAdjoint π K := Iff.rfl
/-- Characterization of `IsRateConstantMatrix` by `(RCM1)`–`(RCM3)`. -/
@[simp, grind =]
theorem isRateConstantMatrix_iff {K : Matrix ι ι ℝ} {π : ι → ℝ} :
    IsRateConstantMatrix K π ↔ K.IsMetzler ∧ (∀ j : ι, ∑ i : ι, K i j = 0) ∧
      (∀ i : ι, 0 < π i) ∧ (∑ i : ι, π i = 1) ∧ IsPiSelfAdjoint π K := Iff.rfl
theorem IsRateConstantMatrix.isMetzler {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : K.IsMetzler := hK.1
theorem IsRateConstantMatrix.colSum_eq_zero {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (j : ι) : ∑ i : ι, K i j = 0 := hK.2.1 j
theorem IsRateConstantMatrix.pi_pos {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (i : ι) : 0 < π i := hK.2.2.1 i
theorem IsRateConstantMatrix.pi_ne_zero {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (i : ι) : π i ≠ 0 := (hK.pi_pos i).ne'
theorem IsRateConstantMatrix.pi_nonneg {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (i : ι) : 0 ≤ π i := (hK.pi_pos i).le
theorem IsRateConstantMatrix.pi_sum_eq_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : ∑ i : ι, π i = 1 := hK.2.2.2.1
theorem IsRateConstantMatrix.isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : IsPiSelfAdjoint π K := hK.2.2.2.2
/-- Detailed balance identity `K i j * π j = K j i * π i` (`main.tex:52`). -/
theorem IsRateConstantMatrix.detailedBalance {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (i j : ι) : K i j * π j = K j i * π i :=
  (hK.isPiSelfAdjoint.apply i j).trans (mul_comm _ _)
/-- The stationary weight `π` is a probability distribution on `ι`. -/
theorem IsRateConstantMatrix.isProbDist {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : ProbabilityTheory.IsProbDist π :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨hK.pi_nonneg, hK.pi_sum_eq_one⟩
/-- Any index type supporting a rate constant matrix is nonempty. -/
theorem IsRateConstantMatrix.nonempty {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : Nonempty ι := hK.isProbDist.nonempty
/-- The transpose `Kᵀ` of a rate constant matrix is a row-conservative Markov generator. -/
theorem IsRateConstantMatrix.transpose_isMarkovGenerator {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : Kᵀ.IsMarkovGenerator :=
  Matrix.isMarkovGenerator_iff.mpr ⟨hK.isMetzler.transpose, fun j ↦ hK.colSum_eq_zero j⟩
/-- Diagonal entries of a rate constant matrix are nonpositive (`K i i ≤ 0`). -/
theorem IsRateConstantMatrix.diag_nonpos {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (i : ι) : K i i ≤ 0 :=
  hK.transpose_isMarkovGenerator.diag_nonpos i
/-- Under detailed balance (`IsPiSelfAdjoint π K`) with `π i ≠ 0`, zero column sums `1ᵀ K = 0` are
equivalent to `K *ᵥ π = 0` (`main.tex:205-207`). -/
theorem colSum_eq_zero_iff_mulVec_eq_zero_of_isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) (hsa : IsPiSelfAdjoint π K) :
    (∀ j : ι, ∑ i : ι, K i j = 0) ↔ K *ᵥ π = 0 := by
  refine ⟨fun hcol ↦ funext fun i ↦ ?_, fun hmul j ↦ ?_⟩
  · have hsum : ∑ j, K i j * π j = π i * ∑ j, K j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsa.apply i j
    simp [Matrix.mulVec, dotProduct, hsum, hcol i]
  · have hi := congrFun hmul j
    have hsum : ∑ i, K j i * π i = π j * ∑ i, K i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hsa.apply j i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hsum, mul_eq_zero] at hi
    exact hi.resolve_left (hπ j)

/-- A rate constant matrix annihilates its stationary distribution: `K *ᵥ π = 0`. -/
theorem IsRateConstantMatrix.mulVec_pi_eq_zero {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : K *ᵥ π = 0 :=
  (colSum_eq_zero_iff_mulVec_eq_zero_of_isPiSelfAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint).mp
    hK.colSum_eq_zero
/-- The stationary distribution `π` is normalized in the `π`-norm: `‖π‖_π = 1` (`main.tex:215`). -/
theorem IsRateConstantMatrix.piNorm_pi_eq_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : piNorm π π = 1 :=
  piNorm_weight_of_sum_eq_one hK.pi_pos hK.pi_sum_eq_one

/-- Edge-difference quadratic form identity for any symmetric matrix `L` with `L *ᵥ 1 = 0`. -/
theorem dotProduct_mulVec_eq_half_sum_of_isSymm_of_mulVec_one {L : Matrix ι ι ℝ}
    (hsym : L.IsSymm) (h1 : L *ᵥ (fun _ ↦ 1) = 0) (a : ι → ℝ) :
    a ⬝ᵥ (L *ᵥ a) = (1 / 2) * ∑ i : ι, ∑ j : ι, (-L i j) * (a i - a j) ^ 2 := by
  have hrow (i : ι) : ∑ j, L i j = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun h1 i
  have hcol (j : ι) : ∑ i, L i j = 0 := by
    rw [← hrow j]; exact Finset.sum_congr rfl fun i _ ↦ (hsym.apply i j).symm
  have hcomm : ∑ i, ∑ j, a j ^ 2 * (-L i j) = ∑ j, a j ^ 2 * (-∑ i, L i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hexp : ∑ i, ∑ j, (-L i j) * (a i - a j) ^ 2 =
      (∑ i, a i ^ 2 * (-∑ j, L i j)) + (∑ j, a j ^ 2 * (-∑ i, L i j)) + 2 * (a ⬝ᵥ (L *ᵥ a)) := by
    rw [← hcomm]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]; simp only [hrow, hcol, neg_zero, mul_zero, Finset.sum_const_zero, zero_add]; ring

section GraphLaplacian
variable [DecidableEq ι]

/-- Weighted graph Laplacian `L = -K Π` associated with `K` and `π` (`main.tex:224`). -/
def graphLaplacian (K : Matrix ι ι ℝ) (π : ι → ℝ) : Matrix ι ι ℝ := -(K * Matrix.diagonal π)
/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def (K : Matrix ι ι ℝ) (π : ι → ℝ) :
    graphLaplacian K π = -(K * Matrix.diagonal π) := by rfl
/-- Entrywise evaluation `graphLaplacian K π i j = -(K i j * π j)`. -/
@[simp, grind =]
theorem graphLaplacian_apply (K : Matrix ι ι ℝ) (π : ι → ℝ) (i j : ι) :
    graphLaplacian K π i j = -(K i j * π j) := by simp [graphLaplacian_def, Matrix.mul_diagonal]
/-- Rate constant matrix `K = -L Π⁻¹` reconstructed from a graph Laplacian `L` (`main.tex:225`). -/
def rateMatrixOfLaplacian (L : Matrix ι ι ℝ) (π : ι → ℝ) : Matrix ι ι ℝ :=
  -(L * Matrix.diagonal fun i ↦ (π i)⁻¹)
/-- Definitional expansion of `rateMatrixOfLaplacian`. -/
theorem rateMatrixOfLaplacian_def (L : Matrix ι ι ℝ) (π : ι → ℝ) :
    rateMatrixOfLaplacian L π = -(L * Matrix.diagonal fun i ↦ (π i)⁻¹) := by rfl
/-- Entrywise evaluation `rateMatrixOfLaplacian L π i j = -(L i j * (π j)⁻¹)`. -/
@[simp, grind =]
theorem rateMatrixOfLaplacian_apply (L : Matrix ι ι ℝ) (π : ι → ℝ) (i j : ι) :
    rateMatrixOfLaplacian L π i j = -(L i j * (π j)⁻¹) := by
  simp [rateMatrixOfLaplacian_def, Matrix.mul_diagonal]
/-- Round-trip recovery `rateMatrixOfLaplacian (graphLaplacian K π) π = K` for `π i ≠ 0`. -/
theorem rateMatrixOfLaplacian_graphLaplacian {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) : rateMatrixOfLaplacian (graphLaplacian K π) π = K := by
  rw [rateMatrixOfLaplacian_def, graphLaplacian_def, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
    diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (hπ i), Matrix.mul_one]
/-- Round-trip recovery `graphLaplacian (rateMatrixOfLaplacian L π) π = L` for `π i ≠ 0`. -/
theorem graphLaplacian_rateMatrixOfLaplacian {L : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) : graphLaplacian (rateMatrixOfLaplacian L π) π = L := by
  rw [graphLaplacian_def, rateMatrixOfLaplacian_def, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
    diag_mul_diag_eq_one fun i ↦ inv_mul_cancel₀ (hπ i), Matrix.mul_one]
/-- The graph Laplacian `L = -K Π` of a rate constant matrix is symmetric. -/
theorem IsRateConstantMatrix.graphLaplacian_isSymm {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : (graphLaplacian K π).IsSymm := by
  rw [graphLaplacian_def, Matrix.IsSymm, Matrix.transpose_neg, neg_inj]
  exact ((isPiSelfAdjoint_iff_isSymm_mul_diagonal π K).mp hK.isPiSelfAdjoint).eq
/-- The graph Laplacian `L = -K Π` is a Z-matrix (`L i j ≤ 0` for `i ≠ j`). -/
theorem IsRateConstantMatrix.graphLaplacian_isZMatrix {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : (graphLaplacian K π).IsZMatrix :=
  Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    rw [graphLaplacian_apply, neg_nonpos]
    exact mul_nonneg (hK.isMetzler.offDiag hij) (hK.pi_nonneg j)
/-- The graph Laplacian `L = -K Π` annihilates the all-ones vector: `L *ᵥ 1 = 0`. -/
theorem IsRateConstantMatrix.graphLaplacian_mulVec_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : graphLaplacian K π *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using congrFun hK.mulVec_pi_eq_zero i
/-- Edge-difference quadratic identity for `graphLaplacian K π` (`main.tex:1067` sign-repaired). -/
theorem IsRateConstantMatrix.graphLaplacian_quadratic {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (a : ι → ℝ) :
    a ⬝ᵥ (graphLaplacian K π *ᵥ a) =
      (1 / 2) * ∑ i : ι, ∑ j : ι, (-graphLaplacian K π i j) * (a i - a j) ^ 2 :=
  dotProduct_mulVec_eq_half_sum_of_isSymm_of_mulVec_one hK.graphLaplacian_isSymm
    hK.graphLaplacian_mulVec_one a
/-- Weighted quadratic identity (`main.tex:1071` sign-repaired):
`⟨a, K a⟩_π = (1/2) ∑ i, ∑ j, L_{ij} (a_i / π_i - a_j / π_j)^2 ≤ 0`. -/
theorem IsRateConstantMatrix.piInner_mulVec_eq_half_sum_graphLaplacian {K : Matrix ι ι ℝ}
    {π : ι → ℝ} (hK : IsRateConstantMatrix K π) (a : ι → ℝ) :
    piInner π a (K *ᵥ a) =
      (1 / 2) * ∑ i : ι, ∑ j : ι, graphLaplacian K π i j * (a i / π i - a j / π j) ^ 2 := by
  let u : ι → ℝ := fun i ↦ a i / π i
  have hrel : piInner π a (K *ᵥ a) = -(u ⬝ᵥ (graphLaplacian K π *ᵥ u)) := by
    simp only [piInner_def, dotProduct, Matrix.mulVec, graphLaplacian_apply, u,
      Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hj := hK.pi_ne_zero j; field_simp [hj]
  rw [hrel, hK.graphLaplacian_quadratic u, ← mul_neg]
  simp only [u, ← Finset.sum_neg_distrib, neg_mul, neg_neg]
/-- The graph Laplacian `L = -K Π` of a rate constant matrix is positive semidefinite. -/
theorem IsRateConstantMatrix.graphLaplacian_posSemidef {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : (graphLaplacian K π).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact hK.graphLaplacian_isSymm, fun a ↦ ?_⟩
  simp only [star_trivial, hK.graphLaplacian_quadratic]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (by have hz := hK.graphLaplacian_isZMatrix.offDiag_nonpos hij; linarith)
      (sq_nonneg _)
/-- Conversely, every symmetric Z-matrix `L` with `L *ᵥ 1 = 0` and `π ∈ Δ_n^∘` defines a rate
constant matrix `K = -L Π⁻¹` (`main.tex:225`). -/
theorem rateMatrixOfLaplacian_isRateConstantMatrix {L : Matrix ι ι ℝ} {π : ι → ℝ}
    (hsym : L.IsSymm) (hZ : L.IsZMatrix) (h1 : L *ᵥ (fun _ ↦ 1) = 0)
    (hπ : ∀ i : ι, 0 < π i) (hsum : ∑ i : ι, π i = 1) :
    IsRateConstantMatrix (rateMatrixOfLaplacian L π) π := by
  have hsa : IsPiSelfAdjoint π (rateMatrixOfLaplacian L π) := by
    rw [isPiSelfAdjoint_iff_isSymm_mul_diagonal, rateMatrixOfLaplacian_def, Matrix.neg_mul,
      Matrix.mul_assoc, diag_mul_diag_eq_one fun i ↦ inv_mul_cancel₀ (hπ i).ne', Matrix.mul_one]
    exact hsym.neg
  have hmul : rateMatrixOfLaplacian L π *ᵥ π = 0 := by
    ext i; have hi := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, rateMatrixOfLaplacian_apply, Pi.zero_apply] at hi ⊢
    rw [← neg_zero, ← hi, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [neg_mul, mul_assoc, inv_mul_cancel₀ (hπ j).ne', mul_one]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
    (colSum_eq_zero_iff_mulVec_eq_zero_of_isPiSelfAdjoint (fun i ↦ (hπ i).ne') hsa).mpr hmul,
    hπ, hsum, hsa⟩
  rw [rateMatrixOfLaplacian_apply, neg_nonneg]
  exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (inv_nonneg.mpr (hπ j).le)

end GraphLaplacian
end RateConstantMatrixCore

/-! ### 2. Spectral Nonpositivity, Gershgorin Localization, and M-Matrix Structure (`§2.1`) -/

section SpectrumAndMMatrix
variable {ι : Type*} [Fintype ι]

/-- Every rate constant matrix `K` is `π`-negative semidefinite (`main.tex:211`). -/
theorem IsRateConstantMatrix.isPiNegSemidef {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : IsPiNegSemidef π K := by classical
  rw [isPiNegSemidef_def, isPiPosSemidef_iff_posSemidef_mul_diagonal hK.pi_pos,
    Matrix.neg_mul, ← graphLaplacian_def]
  exact hK.graphLaplacian_posSemidef
/-- Every real eigenvalue `μ ∈ spectrum ℝ K` of a rate constant matrix satisfies `μ ≤ 0`
(`main.tex:211`). -/
theorem IsRateConstantMatrix.spectrum_nonpos [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {μ : ℝ} (hμ : μ ∈ spectrum ℝ K) : μ ≤ 0 :=
  ((isPiNegSemidef_iff_spectrum_nonpos hK.pi_pos K).mp hK.isPiNegSemidef).2 μ hμ

/-- **Gershgorin disc localization (`main.tex:211`)**: every real eigenvalue `μ` of a rate constant
matrix `K` lies in some column Gershgorin interval `[2 K_{kk}, 0]`. -/
theorem IsRateConstantMatrix.mem_gershgorinColBall_of_mem_spectrum [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ K) : ∃ k : ι, 2 * K k k ≤ μ ∧ μ ≤ 0 := by
  have hμT : μ ∈ spectrum ℝ Kᵀ := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, ← Matrix.isUnit_iff_isUnit_det]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ; exact hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμT
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμT
  rw [Metric.mem_closedBall, Real.dist_eq, Matrix.transpose_apply] at hk
  have hrad : ∑ j ∈ Finset.univ.erase k, ‖Kᵀ k j‖ = -K k k := by
    have hcol : K k k + ∑ j ∈ Finset.univ.erase k, K j k = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ K i k) (Finset.mem_univ k)]
      exact hK.colSum_eq_zero k
    have hsum : ∑ j ∈ Finset.univ.erase k, ‖Kᵀ k j‖ = ∑ j ∈ Finset.univ.erase k, K j k :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Matrix.transpose_apply, Real.norm_eq_abs,
          abs_of_nonneg (hK.isMetzler.offDiag (Finset.ne_of_mem_erase hj))]
    linarith
  rw [hrad, abs_le] at hk; exact ⟨k, by linarith, by linarith⟩

/-- Every real eigenvalue `μ ∈ spectrum ℝ K` satisfies `‖μ‖ ≤ K.gershgorinSpectralBound`. -/
theorem IsRateConstantMatrix.norm_le_gershgorinSpectralBound_of_mem_spectrum [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (_hK : IsRateConstantMatrix K π) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ K) : ‖μ‖ ≤ K.gershgorinSpectralBound :=
  Matrix.norm_le_gershgorinSpectralBound_of_mem_spectrum hμ
/-- `0` is always an eigenvalue of a rate constant matrix (`K *ᵥ π = 0`, `main.tex:212-214`). -/
theorem IsRateConstantMatrix.zero_mem_spectrum [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : (0 : ℝ) ∈ spectrum ℝ K := by
  obtain ⟨i₀⟩ := hK.nonempty
  have hne : π ≠ 0 := Function.ne_iff.mpr ⟨i₀, hK.pi_ne_zero i₀⟩
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hK.mulVec_pi_eq_zero), hne⟩

/-- `-K` is an M-matrix (`main.tex:218-220`). -/
theorem IsRateConstantMatrix.neg_isMMatrix [DecidableEq ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) : (-K).IsMMatrix :=
  (Matrix.isZMatrix_iff.mpr fun i j hij ↦
    neg_nonpos.mpr (hK.isMetzler.offDiag hij)).isMMatrix_of_colSum_nonneg
    fun j ↦ by simp [Finset.sum_neg_distrib, hK.colSum_eq_zero j]
/-- Any principal submatrix of `-K` along an injective map is an M-matrix (`main.tex:221`). -/
theorem IsRateConstantMatrix.neg_submatrix_isMMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {f : κ → ι}
    (hf : Function.Injective f) : (-(K.submatrix f f)).IsMMatrix := by classical
  refine (Matrix.isZMatrix_iff.mpr fun i j hij ↦
    neg_nonpos.mpr (hK.isMetzler.offDiag (hf.ne hij))).isMMatrix_of_colSum_nonneg fun j ↦ ?_
  have hle : ∑ i : κ, K (f i) (f j) ≤ ∑ x : ι, K x (f j) := by
    rw [← Finset.sum_image (f := fun x ↦ K x (f j)) fun a _ b _ h ↦ hf h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ hx ↦
      hK.isMetzler.offDiag fun h ↦ hx (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
  rw [hK.colSum_eq_zero (f j)] at hle
  simpa [Finset.sum_neg_distrib] using hle
/-- An invertible principal submatrix `K.submatrix f f` gives a nonsingular M-matrix
`-(K.submatrix f f)`. -/
theorem IsRateConstantMatrix.neg_submatrix_isNonsingularMMatrix_of_isUnit {κ : Type*} [Fintype κ]
    [DecidableEq κ] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {f : κ → ι}
    (hf : Function.Injective f) (hu : IsUnit (K.submatrix f f)) :
    (-(K.submatrix f f)).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isMMatrix_and_isUnit.mpr ⟨hK.neg_submatrix_isMMatrix hf, hu.neg⟩
/-- If `K_{SS}` is invertible, then `K_{SS}⁻¹ ≤ O` entrywise (`main.tex:222`). -/
theorem IsRateConstantMatrix.submatrix_inv_nonpos_of_isUnit {κ : Type*} [Fintype κ]
    [DecidableEq κ] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {f : κ → ι}
    (hf : Function.Injective f) (hu : IsUnit (K.submatrix f f)) (r c : κ) :
    (K.submatrix f f)⁻¹ r c ≤ 0 :=
  Matrix.inv_nonpos_of_neg_isNonsingularMMatrix
    (hK.neg_submatrix_isNonsingularMMatrix_of_isUnit hf hu) r c
/-- If `K_{SS}` is invertible, then `K_{SS}` is `π_S`-negative definite. -/
theorem IsRateConstantMatrix.isPiNegDef_submatrix_of_isUnit {κ : Type*} [Fintype κ]
    [DecidableEq κ] {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π) {f : κ → ι}
    (hu : IsUnit (K.submatrix f f)) : IsPiNegDef (π ∘ f) (K.submatrix f f) := by
  have hπf : ∀ k : κ, 0 < (π ∘ f) k := fun k ↦ hK.pi_pos (f k)
  rw [isPiNegDef_def, isPiPosDef_iff_isPiPosSemidef_and_isUnit hπf]
  exact ⟨((isPiNegSemidef_def _ _).mp hK.isPiNegSemidef).submatrix f, hu.neg⟩
/-- When `-K` is an almost non-singular M-matrix (e.g. irreducible kinetic network), every proper
principal subblock `K_{SS}` (`S ≠ univ`) is invertible (`main.tex:222, 293`). -/
theorem IsRateConstantMatrix.isUnit_submatrix_of_isAlmostNonsingularMMatrix [DecidableEq ι]
    {K : Matrix ι ι ℝ} {π : ι → ℝ} (_hK : IsRateConstantMatrix K π)
    (halm : (-K).IsAlmostNonsingularMMatrix) {S : Finset ι} (hS : S ≠ Finset.univ) :
    IsUnit (K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) :=
  Matrix.isUnit_of_neg_isNonsingularMMatrix (halm.finsetSchurComplement hS).1

end SpectrumAndMMatrix

/-! ### 3. Master Equations with Detailed Balance (`§2.2`, `prop:solution`) -/

section MasterEquationSemigroup
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Master equation ODE (`def:master`, `main.tex:41, 229`)**: `x(t) = exp (t • K) *ᵥ p` solves
`ẋ(t) = K *ᵥ x(t)` for all `t : ℝ`. -/
theorem hasDerivAt_exp_smul_mulVec (K : Matrix ι ι ℝ) (p : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • K) *ᵥ p)
      (K *ᵥ (NormedSpace.exp (t • K) *ᵥ p)) t := by
  open scoped Matrix.Norms.Operator in
  let evalP : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    ({ toFun := fun A ↦ A *ᵥ p, map_add' := fun A B ↦ Matrix.add_mulVec A B p
       map_smul' := fun c A ↦ Matrix.smul_mulVec c A p } :
      Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap
  exact (evalP.hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul_left K t)).congr_deriv
    (Matrix.mulVec_mulVec p K (NormedSpace.exp (t • K))).symm

/-- Property `(E1)` (`main.tex:233`): `exp (t • K) ≥ O` entrywise for `0 ≤ t`. -/
theorem IsRateConstantMatrix.exp_smul_isEntrywiseNonneg {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • K)).IsEntrywiseNonneg :=
  (Matrix.isMetzler_iff_forall_exp_nonneg K).mp hK.isMetzler t ht
/-- Property `(E2)` (`main.tex:234`): every column of `exp (t • K)` sums to `1` for all `t : ℝ`. -/
theorem IsRateConstantMatrix.sum_exp_smul_col_eq_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (t : ℝ) (j : ι) :
    ∑ i : ι, NormedSpace.exp (t • K) i j = 1 := by
  have hrow := Matrix.sum_exp_smul_row_eq_one hK.transpose_isMarkovGenerator.row_sum t j
  rwa [← Matrix.transpose_smul, Matrix.exp_transpose] at hrow
/-- Property `(E3)` (`main.tex:235`): `exp (t • K)` is `π`-self-adjoint for all `t : ℝ`. -/
theorem IsRateConstantMatrix.exp_smul_isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (t : ℝ) : IsPiSelfAdjoint π (NormedSpace.exp (t • K)) :=
  (hK.isPiSelfAdjoint.smul t).exp hK.pi_ne_zero

/-- Under `(E3)`, unit column sums `1ᵀ exp(t K) = 1ᵀ` are equivalent to invariance `exp(t K) π = π`
(`main.tex:240`). -/
theorem sum_exp_smul_col_eq_one_iff_mulVec_eq_self {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) (t : ℝ) (hsa : IsPiSelfAdjoint π (NormedSpace.exp (t • K))) :
    (∀ j : ι, ∑ i : ι, NormedSpace.exp (t • K) i j = 1) ↔ NormedSpace.exp (t • K) *ᵥ π = π := by
  refine ⟨fun hcol ↦ funext fun i ↦ ?_, fun hmul j ↦ ?_⟩
  · have hsum : ∑ j, NormedSpace.exp (t • K) i j * π j =
        π i * ∑ j, NormedSpace.exp (t • K) j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsa.apply i j
    simp [Matrix.mulVec, dotProduct, hsum, hcol i]
  · have hi := congrFun hmul j
    have hsum : ∑ i, NormedSpace.exp (t • K) j i * π i =
        π j * ∑ i, NormedSpace.exp (t • K) i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hsa.apply j i
    simp only [Matrix.mulVec, dotProduct, hsum] at hi
    exact mul_left_cancel₀ (hπ j) (hi.trans (mul_one (π j)).symm)

/-- **`prop:solution` (part 1, `main.tex:246`)**: if `p` is a probability distribution (`p ∈ Δ_n`),
then `exp (t • K) *ᵥ p` remains a probability distribution for all `0 ≤ t`. -/
theorem IsRateConstantMatrix.exp_smul_mulVec_isProbDist {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {p : ι → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {t : ℝ} (ht : 0 ≤ t) : ProbabilityTheory.IsProbDist (NormedSpace.exp (t • K) *ᵥ p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨(hK.exp_smul_isEntrywiseNonneg ht).mulVec_nonneg hp.nonneg, ?_⟩
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hK.sum_exp_smul_col_eq_one t, one_mul, hp.sum_eq_one]
/-- **`prop:solution` (part 1 on `Convexity.StdSimplex`, `main.tex:246`)**: simplex invariance
of `exp (t • K) *ᵥ p` for `0 ≤ t`. -/
theorem IsRateConstantMatrix.exp_smul_mulVec_mem_stdSimplex {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {p : ι → ℝ}
    (hp : p ∈ Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • K) *ᵥ p ∈
      Set.range (fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp
    (hK.exp_smul_mulVec_isProbDist (ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mpr hp) ht)
/-- **`prop:solution` (part 2, `main.tex:247`)**: `exp (t • K) *ᵥ π = π` for all `t : ℝ`. -/
theorem IsRateConstantMatrix.exp_smul_mulVec_pi {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (t : ℝ) : NormedSpace.exp (t • K) *ᵥ π = π :=
  (sum_exp_smul_col_eq_one_iff_mulVec_eq_self hK.pi_ne_zero t (hK.exp_smul_isPiSelfAdjoint t)).mp
    (hK.sum_exp_smul_col_eq_one t)
/-- **Linearity of master equation solutions (`main.tex:256-257`)**. -/
theorem exp_smul_mulVec_linear (K : Matrix ι ι ℝ) (t a b : ℝ) (p q : ι → ℝ) :
    NormedSpace.exp (t • K) *ᵥ (a • p + b • q) =
      a • (NormedSpace.exp (t • K) *ᵥ p) + b • (NormedSpace.exp (t • K) *ᵥ q) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

private lemma exp_smul_mulVec_piEigenvector (K : Matrix ι ι ℝ) {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hsa : IsPiSelfAdjoint π K) (t : ℝ) (k : ι) :
    NormedSpace.exp (t • K) *ᵥ piEigenvector π K hπ hsa k =
      Real.exp (t * piEigenvalues π K hπ hsa k) • piEigenvector π K hπ hsa k := by
  let u := piEigenvector π K hπ hsa k; let lam := piEigenvalues π K hπ hsa k
  have hpow (n : ℕ) : ((t • K) ^ n) *ᵥ u = ((t * lam) ^ n) • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        mulVec_piEigenvector hπ hsa k, smul_smul, smul_smul, pow_succ']; congr 1; ring
  let mulU : Matrix ι ι ℝ →+ (ι → ℝ) :=
    ⟨⟨fun A ↦ A *ᵥ u, Matrix.zero_mulVec u⟩, fun A B ↦ Matrix.add_mulVec A B u⟩
  have hcont : Continuous mulU := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
  have hlhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (t * lam) ^ n) • u)
      (NormedSpace.exp (t • K) *ᵥ u) := by
    open scoped Matrix.Norms.Operator in
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • K)).map mulU hcont).congr_fun
      fun n ↦ ?_
    simp only [Function.comp_apply, mulU, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.smul_mulVec, hpow n, smul_smul]
  have hrhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (t * lam) ^ n) • u)
      (Real.exp (t * lam) • u) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * lam)).smul_const u
    rw [← Real.exp_eq_exp_ℝ] at h; exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]
  exact hlhs.unique hrhs

/-- Every real eigenvalue `μ ∈ spectrum ℝ (exp (t • K))` (`0 ≤ t`) lies in `[0, 1]`
(`main.tex:258`). -/
theorem IsRateConstantMatrix.exp_smul_spectrum_mem_Icc {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {t : ℝ} (ht : 0 ≤ t) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (NormedSpace.exp (t • K))) : μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hsaE := hK.exp_smul_isPiSelfAdjoint t
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  have hv : NormedSpace.exp (t • K) *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  let u := piEigenvector π K hK.pi_pos hK.isPiSelfAdjoint
  have hexp_v : (∑ j : ι, piInner π (u j) v • u j) = v :=
    sum_piInner_smul_eq_of_isPiOrthonormal hK.pi_pos
      (isPiOrthonormal_piEigenvector hK.pi_pos hK.isPiSelfAdjoint) rfl v
  obtain ⟨j, hj⟩ : ∃ j : ι, piInner π (u j) v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (by rw [← hexp_v]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j])
  have h1 : piInner π (u j) (NormedSpace.exp (t • K) *ᵥ v) = μ * piInner π (u j) v := by
    rw [hv, piInner_smul_right]
  have h2 : piInner π (u j) (NormedSpace.exp (t • K) *ᵥ v) =
      Real.exp (t * piEigenvalues π K hK.pi_pos hK.isPiSelfAdjoint j) * piInner π (u j) v := by
    rw [piInner_mulVec_right π hK.pi_ne_zero,
      (isPiSelfAdjoint_iff_piAdjoint hK.pi_ne_zero _).mp hsaE,
      exp_smul_mulVec_piEigenvector K hK.pi_pos hK.isPiSelfAdjoint t j, piInner_smul_left]
  rw [mul_right_cancel₀ hj (h1.symm.trans h2)]
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht
    (hK.spectrum_nonpos (piEigenvalues_mem_spectrum_real hK.pi_pos hK.isPiSelfAdjoint j)))⟩

/-- For `0 ≤ t`, `exp (t • K)` is `π`-positive semidefinite and satisfies
`0 ⪯_π exp (t • K) ⪯_π I`. -/
theorem IsRateConstantMatrix.exp_smul_piLoewnerLe_one {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {t : ℝ} (ht : 0 ≤ t) :
    IsPiPosSemidef π (NormedSpace.exp (t • K)) ∧
      piLoewnerLe π (NormedSpace.exp (t • K)) (1 : Matrix ι ι ℝ) := by
  have hsaE := hK.exp_smul_isPiSelfAdjoint t
  refine ⟨(isPiPosSemidef_iff_spectrum_nonneg hK.pi_pos _).mpr
      ⟨hsaE, fun μ hμ ↦ (hK.exp_smul_spectrum_mem_Icc ht hμ).1⟩, ?_⟩
  simpa using (piLoewnerLe_smul_one_iff hK.pi_pos (1 : ℝ)).mpr
    ⟨hsaE, fun μ hμ ↦ (hK.exp_smul_spectrum_mem_Icc ht hμ).2⟩

end MasterEquationSemigroup

/-! ### 4. Quasi-Steady-State Approximation and Schur Complement (`§2.3`) -/

section QSSAAndSchur
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **QSSA algebraic subspace (`def:slow-space`, `main.tex:290`)**:
`W = {y ∈ ℝ^ι | K_{SS} y_S + K_{ST} y_T = 0}` where `T = Sᶜ`. -/
def qssaSubspace (K : Matrix ι ι ℝ) (S : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {y : ι → ℝ |
    K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) *ᵥ (fun i : S ↦ y i.1) +
      K.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι) *ᵥ
        (fun j : (Sᶜ : Finset ι) ↦ y j.1) = 0}
  zero_mem' := by ext i; simp [Matrix.mulVec, dotProduct]
  add_mem' {x y} hx hy := by
    ext i; have hxi := congrFun hx i; have hyi := congrFun hy i
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, mul_add,
      Finset.sum_add_distrib] at hxi hyi ⊢; linarith
  smul_mem' c {y} hy := by
    change _ = 0 at hy ⊢
    rw [show (fun i : S ↦ (c • y) i.1) = c • (fun i : S ↦ y i.1) from rfl,
      show (fun j : (Sᶜ : Finset ι) ↦ (c • y) j.1) = c • (fun j : (Sᶜ : Finset ι) ↦ y j.1) from rfl,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hy, smul_zero]

/-- Membership characterization for `qssaSubspace K S`. -/
theorem mem_qssaSubspace_iff (K : Matrix ι ι ℝ) (S : Finset ι) (y : ι → ℝ) :
    y ∈ qssaSubspace K S ↔
      K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) *ᵥ (fun i : S ↦ y i.1) +
        K.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι) *ᵥ
          (fun j : (Sᶜ : Finset ι) ↦ y j.1) = 0 := Iff.rfl
/-- Row-wise characterization `y ∈ qssaSubspace K S ↔ ∀ i : S, (K *ᵥ y) i.1 = 0`. -/
theorem mem_qssaSubspace_iff_forall_mulVec (K : Matrix ι ι ℝ) (S : Finset ι) (y : ι → ℝ) :
    y ∈ qssaSubspace K S ↔ ∀ i : S, (K *ᵥ y) i.1 = 0 := by
  rw [mem_qssaSubspace_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
  rw [Finset.sum_coe_sort S (fun j ↦ K i.1 j * y j),
    Finset.sum_coe_sort Sᶜ (fun j ↦ K i.1 j * y j), Finset.sum_add_sum_compl]
/-- The stationary distribution `π` always belongs to `qssaSubspace K S`. -/
theorem IsRateConstantMatrix.pi_mem_qssaSubspace {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (S : Finset ι) : π ∈ qssaSubspace K S :=
  (mem_qssaSubspace_iff_forall_mulVec K S π).mpr fun i ↦ congrFun hK.mulVec_pi_eq_zero i.1

/-- **QSSA fast-variable elimination (`eq:x_S-from-x_T`, `main.tex:296`)**: when `K_{SS}` is
invertible, `y ∈ qssaSubspace K S ↔ y_S = -K_{SS}⁻¹ K_{ST} y_T`. -/
theorem mem_qssaSubspace_iff_submatrix_eq {K : Matrix ι ι ℝ} {S : Finset ι}
    (hS : IsUnit (K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))) (y : ι → ℝ) :
    y ∈ qssaSubspace K S ↔
      (fun i : S ↦ y i.1) =
        -((K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))⁻¹ *ᵥ
          (K.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι) *ᵥ
            (fun j : (Sᶜ : Finset ι) ↦ y j.1))) := by
  let Kss := K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)
  let Kst := K.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι)
  let yS : S → ℝ := fun i ↦ y i.1; let yT : (Sᶜ : Finset ι) → ℝ := fun j ↦ y j.1
  have hdet : IsUnit Kss.det := (Matrix.isUnit_iff_isUnit_det Kss).mp hS
  rw [mem_qssaSubspace_iff]; change Kss *ᵥ yS + Kst *ᵥ yT = 0 ↔ yS = -(Kss⁻¹ *ᵥ (Kst *ᵥ yT))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Kss *ᵥ yS = -(Kst *ᵥ yT) := eq_neg_of_add_eq_zero_left h
    rw [← Matrix.one_mulVec yS, ← Matrix.nonsing_inv_mul Kss hdet,
      ← Matrix.mulVec_mulVec yS Kss⁻¹ Kss, h1, Matrix.mulVec_neg]
  · rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Kss hdet,
      Matrix.one_mulVec, neg_add_cancel]

/-- **Schur complement `D = K_{TT} - K_{TS} K_{SS}⁻¹ K_{ST}` (`main.tex:305`)**. -/
def schurComplement (K : Matrix ι ι ℝ) (S : Finset ι) :
    Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ :=
  Matrix.finsetSchurComplement K S
/-- Definitional expansion of `schurComplement`. -/
theorem schurComplement_def (K : Matrix ι ι ℝ) (S : Finset ι) :
    schurComplement K S = Matrix.finsetSchurComplement K S := by rfl

/-- The Schur complement `D` is `(π_T)`-self-adjoint (`main.tex:306`). -/
theorem IsRateConstantMatrix.schurComplement_isPiSelfAdjoint {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (S : Finset ι) :
    IsPiSelfAdjoint (π ∘ Subtype.val) (schurComplement K S) := by
  let πS : S → ℝ := π ∘ Subtype.val; let πT : (Sᶜ : Finset ι) → ℝ := π ∘ Subtype.val
  let Kst := K.submatrix (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι)
  have hπS : ∀ i : S, πS i ≠ 0 := fun i ↦ hK.pi_ne_zero i.1
  have hπT : ∀ j : (Sᶜ : Finset ι), πT j ≠ 0 := fun j ↦ hK.pi_ne_zero j.1
  have hadj := piAdjoint_submatrix_eq_of_isPiSelfAdjoint hK.pi_ne_zero hK.isPiSelfAdjoint
    (Subtype.val : S → ι) (Subtype.val : (Sᶜ : Finset ι) → ι)
  rw [schurComplement_def, Matrix.finsetSchurComplement_def, ← hadj]
  exact (hK.isPiSelfAdjoint.submatrix Subtype.val).sub
    (((hK.isPiSelfAdjoint.submatrix Subtype.val).inv hπS).piAdjoint_mul_mul hπS hπT Kst)

/-- **`§2.3` Schur complement rate-constant closure (`main.tex:306`)**: if `K_{SS}` is invertible
and `T = Sᶜ` is nonempty, then `D = schurComplement K S` is a rate constant matrix with stationary
distribution `normalizedSubweight π T`. -/
theorem IsRateConstantMatrix.schurComplement_isRateConstantMatrix {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (S : Finset ι) [Nonempty (Sᶜ : Finset ι)]
    (hS : IsUnit (K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))) :
    IsRateConstantMatrix (schurComplement K S) (normalizedSubweight π (Sᶜ : Finset ι)) := by
  have hZ_neg : (-schurComplement K S).IsZMatrix := by
    rw [schurComplement_def, ← Matrix.finsetSchurComplement_neg]
    exact hK.neg_isMMatrix.isZMatrix.finsetSchurComplement S
      (hK.neg_submatrix_isNonsingularMMatrix_of_isUnit Subtype.val_injective hS)
  have hsa_sub := hK.schurComplement_isPiSelfAdjoint S
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ by
      have hz := hZ_neg.offDiag_nonpos hij
      simp only [Matrix.neg_apply, neg_nonpos] at hz; exact hz,
    Matrix.finsetSchurComplement_colSum_eq_zero S hS hK.colSum_eq_zero,
    normalizedSubweight_pos hK.pi_pos, sum_normalizedSubweight_eq_one hK.pi_pos,
    (isPiSelfAdjoint_def _ _).mpr fun i j ↦ ?_⟩
  simp only [normalizedSubweight_def]
  have h1 := hsa_sub.apply i j; simp only [Function.comp_apply] at h1
  rw [mul_div_assoc', div_mul_eq_mul_div, h1]

/-- The Schur complement `D = schurComplement K S` is `π_T`-negative semidefinite. -/
theorem IsRateConstantMatrix.schurComplement_isPiNegSemidef {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (S : Finset ι)
    (hS : IsUnit (K.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι))) :
    IsPiNegSemidef (π ∘ Subtype.val) (schurComplement K S) := by
  rcases isEmpty_or_nonempty (Sᶜ : Finset ι) with hE | hNE
  · rw [isPiNegSemidef_def, isPiPosSemidef_def]
    exact ⟨(hK.schurComplement_isPiSelfAdjoint S).neg, fun a ↦ by simp [piInner_def]⟩
  · have hpsd := (hK.schurComplement_isRateConstantMatrix S hS).isPiNegSemidef
    rw [isPiNegSemidef_def, isPiPosSemidef_def] at hpsd ⊢
    refine ⟨(hK.schurComplement_isPiSelfAdjoint S).neg, fun a ↦ ?_⟩
    have hsum_pos : 0 < ∑ k : (Sᶜ : Finset ι), π k.1 :=
      Finset.sum_pos (fun k _ ↦ hK.pi_pos k.1) Finset.univ_nonempty
    have hscaled :
        piInner (normalizedSubweight π (Sᶜ : Finset ι)) a ((-schurComplement K S) *ᵥ a) =
          (∑ k : (Sᶜ : Finset ι), π k.1) *
            piInner (π ∘ Subtype.val) a ((-schurComplement K S) *ᵥ a) := by
      simp only [piInner_def, normalizedSubweight_def, Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hsum_pos.ne', hK.pi_ne_zero j.1]
    have hnonneg := hpsd.2 a; rw [hscaled] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg hsum_pos

/-- **Iterated QSSA associativity (`main.tex:308`)**: eliminating `I` first and then `J` (restricted
to `Iᶜ`) yields the same Schur complement as eliminating `I ∪ J` at once, up to
`Matrix.complSubtypeComplEquiv I J`. -/
theorem IsRateConstantMatrix.schurComplement_schurComplement {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {I J : Finset ι}
    (hIJ : IsUnit (K.submatrix (Subtype.val : ↥(I ∪ J) → ι) (Subtype.val : ↥(I ∪ J) → ι))) :
    schurComplement (schurComplement K I) (J.subtype (· ∈ (Iᶜ : Finset ι))) =
      (schurComplement K (I ∪ J)).submatrix
        (Matrix.complSubtypeComplEquiv I J) (Matrix.complSubtypeComplEquiv I J) := by
  let f : ↥I → ↥(I ∪ J) := fun x ↦ ⟨x.1, Finset.mem_union_left J x.2⟩
  have hI_ns : ((-(K.submatrix (Subtype.val : ↥(I ∪ J) → ι)
      (Subtype.val : ↥(I ∪ J) → ι))).submatrix f f).IsNonsingularMMatrix :=
    (hK.neg_submatrix_isNonsingularMMatrix_of_isUnit Subtype.val_injective hIJ).submatrix_injective
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(I ∪ J) ↦ z.1) h)
  exact Matrix.finsetSchurComplement_finsetSchurComplement K
    (Matrix.isUnit_of_neg_isNonsingularMMatrix hI_ns) hIJ

end QSSAAndSchur

/-! ### 5. Canonical Ensemble (`eq:canonical`) and Concrete `Fin 3` Witness -/

section CanonicalEnsembleAndWitness
variable {ι : Type*} [Fintype ι]

/-- **Boltzmann distribution (`main.tex:71-75`)** at inverse temperature `β = 1 / (R T)` for
equilibrium-state potential energies `E : ι → ℝ`. -/
def boltzmannDistribution (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-β * E i) / ∑ j : ι, Real.exp (-β * E j)
/-- Definitional expansion of `boltzmannDistribution`. -/
theorem boltzmannDistribution_def (E : ι → ℝ) (β : ℝ) (i : ι) :
    boltzmannDistribution E β i = Real.exp (-β * E i) / ∑ j : ι, Real.exp (-β * E j) := by rfl
/-- Every coordinate of `boltzmannDistribution E β` is strictly positive when `[Nonempty ι]`. -/
theorem boltzmannDistribution_pos [Nonempty ι] (E : ι → ℝ) (β : ℝ) (i : ι) :
    0 < boltzmannDistribution E β i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
/-- The Boltzmann distribution sums to `1` on nonempty `ι`. -/
theorem sum_boltzmannDistribution_eq_one [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    ∑ i : ι, boltzmannDistribution E β i = 1 := by
  simp only [boltzmannDistribution_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
/-- **Canonical-ensemble rate constant matrix (`eq:canonical`, `main.tex:64`)** with prefactor
`prefactor = Γ * (k_B * T / h) ≥ 0`, inverse temperature `β = 1 / (R T)`, state energies `E`, and
symmetric transition-state barrier energies `E_ts`. -/
def canonicalRateMatrix [DecidableEq ι] (E : ι → ℝ) (E_ts : ι → ι → ℝ) (β prefactor : ℝ) :
    Matrix ι ι ℝ :=
  fun i j ↦
    if i = j then -∑ k ∈ Finset.univ.erase j, prefactor * Real.exp (-β * (E_ts k j - E j))
    else prefactor * Real.exp (-β * (E_ts i j - E j))

/-- The canonical-ensemble rate matrix (`eq:canonical`) satisfies `IsRateConstantMatrix` with
respect to `boltzmannDistribution E β` whenever `E_ts` is symmetric and `prefactor ≥ 0`. -/
theorem canonicalRateMatrix_isRateConstantMatrix [DecidableEq ι] [Nonempty ι]
    (E : ι → ℝ) (E_ts : ι → ι → ℝ) (β prefactor : ℝ)
    (hpref : 0 ≤ prefactor) (hsym : ∀ i j, E_ts i j = E_ts j i) :
    IsRateConstantMatrix (canonicalRateMatrix E E_ts β prefactor) (boltzmannDistribution E β) := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun j ↦ ?_,
    boltzmannDistribution_pos E β, sum_boltzmannDistribution_eq_one E β,
    (isPiSelfAdjoint_def _ _).mpr fun i j ↦ ?_⟩
  · simp only [canonicalRateMatrix, hij, ↓reduceIte]; exact mul_nonneg hpref (Real.exp_pos _).le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp only [canonicalRateMatrix, ↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase j,
        (if x = j then -∑ k ∈ Finset.univ.erase j, prefactor * Real.exp (-β * (E_ts k j - E j))
          else prefactor * Real.exp (-β * (E_ts x j - E j))) =
        ∑ x ∈ Finset.univ.erase j, prefactor * Real.exp (-β * (E_ts x j - E j)) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right fun h ↦ absurd h (Finset.mem_erase.mp hx).1
    rw [hrest, neg_add_cancel]
  · by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp only [canonicalRateMatrix, hij, Ne.symm hij, ↓reduceIte, boltzmannDistribution_def,
        hsym i j]
      have h1 : Real.exp (-β * (E_ts j i - E j)) * Real.exp (-β * E j) =
          Real.exp (-β * E i) * Real.exp (-β * (E_ts j i - E i)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hZ : (∑ k : ι, Real.exp (-β * E k)) ≠ 0 :=
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
      rw [mul_div_assoc', div_mul_eq_mul_div, div_left_inj₀ hZ, mul_assoc, h1]; ring

/-- Concrete `Fin 3` positive witness verifying non-vacuity of `IsRateConstantMatrix`,
nonsingular fast block `K_{SS}`, entrywise nonpositivity `K_{SS}⁻¹ ≤ O`, probability simplex
preservation, and QSSA Schur complement rate-constant closure. -/
theorem rateConstantMatrix_pos_witness_fin_three :
    let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, 3], ![2, -4, 2], ![1, 1, -5]]
    let S : Finset (Fin 3) := {0}; let p : Fin 3 → ℝ := ![1, 0, 0]
    IsRateConstantMatrix K π ∧ ¬ K.IsSymm ∧
      IsUnit (K.submatrix (Subtype.val : S → Fin 3) (Subtype.val : S → Fin 3)) ∧
      (K.submatrix (Subtype.val : S → Fin 3) (Subtype.val : S → Fin 3))⁻¹
        ⟨0, Finset.mem_singleton_self 0⟩ ⟨0, Finset.mem_singleton_self 0⟩ < 0 ∧
      ProbabilityTheory.IsProbDist (NormedSpace.exp ((1 : ℝ) • K) *ᵥ p) ∧
      IsRateConstantMatrix (schurComplement K S) (normalizedSubweight π (Sᶜ : Finset (Fin 3))) := by
  dsimp only
  let π : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(-3 : ℝ), 3, 3], ![2, -4, 2], ![1, 1, -5]]
  let S : Finset (Fin 3) := {0}; let p : Fin 3 → ℝ := ![1, 0, 0]
  have hK : IsRateConstantMatrix K π := by
    refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
      fun j ↦ by fin_cases j <;> simp [K, Fin.sum_univ_three] <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [π], by simp [π, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [K, π] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [K]
  let Kss := K.submatrix (Subtype.val : S → Fin 3) (Subtype.val : S → Fin 3)
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
  let _ : Unique S := ⟨⟨i0⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  have hdet : Kss.det = -3 := by
    rw [Matrix.det_unique]; change K (default : S).1 (default : S).1 = -3
    rw [Subsingleton.elim (default : S) i0]; simp [i0, K]
  have hu : IsUnit Kss := (Matrix.isUnit_iff_isUnit_det Kss).mpr (by rw [hdet]; norm_num)
  have hinv_eq : Kss⁻¹ = Matrix.of fun (_ _ : S) ↦ (-1 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext a b
    rw [Subsingleton.elim a i0, Subsingleton.elim b i0]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    change K i0.1 i0.1 * (-1 / 3 : ℝ) = 1; simp [i0, K]; norm_num
  have hp : ProbabilityTheory.IsProbDist p := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_three]⟩
  let _ : Nonempty (Sᶜ : Finset (Fin 3)) := ⟨⟨1, by decide⟩⟩
  refine ⟨hK, fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [K] at h01,
    hu, by rw [hinv_eq]; norm_num, hK.exp_smul_mulVec_isProbDist hp zero_le_one,
    hK.schurComplement_isRateConstantMatrix S hu⟩

end CanonicalEnsembleAndWitness
end Papers.arxiv_2312_05470
