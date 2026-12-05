module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Kolar-Požun, Mitja Jančič, Miha
   Rot, Gregor Kosec, "Oscillatory behaviour of the RBF-FD approximation accuracy under
   increasing stencil size", arXiv:2303.02252, https://arxiv.org/abs/2303.02252, DOI:
   https://doi.org/10.1007/978-3-031-36027-5_40. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02252.Discretization
public import Mathlib.Basic.Real.Sign

/-!
# Error Norms, Global Collocation Error Coupling, and the Signed-Count Indicator $\delta N^\pm$

This module formalizes the pointwise error functionals, global sparse collocation error equation,
signed-count error indicator $\delta N^\pm$, and a concrete 15-node planar disk benchmark witness
from Sections 2--3 of Kolar-Požun, Jančič, Rot, and Kosec, *Oscillatory behaviour of the RBF-FD
approximation accuracy under increasing stencil size* (`arXiv:2303.02252`):

1. **Interior nodes, signed pointwise errors, and error norms**: finite interior node set
   `interiorNodes`, interior node count $N_{\mathrm{int}}$ (`numInteriorNodes`), signed pointwise
   errors `signedPoissonError` ($e_{\mathrm{poiss}}^\pm$) and `signedLaplacianError`
   ($e_{\mathrm{lap}}^\pm$), and max/average interior absolute error norms (`maxInteriorError`,
   `avgInteriorError`, `maxPoissonError`, `avgPoissonError`, `maxLaplacianError`,
   `avgLaplacianError`) together with attainment, nonnegativity, norm equivalence, and vanishing
   characterizations.
2. **Global sparse collocation error coupling**: exact Dirichlet boundary satisfaction
   (`signedPoissonError_of_notMem_interior`), the exact sparse collocation error equation
   $A e_{\mathrm{poiss}}^\pm = -\mathbf{1}_{\mathring{\Omega}} e_{\mathrm{lap}}^\pm$
   (`poissonCollocationMatrix_mulVec_signedPoissonError`), inverse representation
   (`signedPoissonError_eq_neg_inv_mulVec`), and the interior $\ell_1$-stability bound
   $e_{\mathrm{poiss}}^{\mathrm{max}} \le C e_{\mathrm{lap}}^{\mathrm{max}}$
   (`maxPoissonError_le_of_isUnit`).
3. **Signed-count error indicator $\delta N^\pm$**: signed interior node subsets
   `posErrorInteriorNodes` and `negErrorInteriorNodes`, the normalized signed-count indicator
   `signedCountIndicator` ($\delta N^\pm$) and its specializations `deltaNPoiss` and `deltaNLap`,
   the average-sign representation via `Real.sign`, negation antisymmetry and positive-scale
   invariance, $[-1, 1]$ enclosure and quantitative sign-cancellation bound, sharp constant-sign
   ($\pm 1$) characterizations, and root / mixed-sign characterizations.
4. **Non-degenerate 2D intended-domain witness in `poissonDisk`**: the 10-point cubic-unisolvent
   triangular lattice stencil `tenPointTriangularStencil`, the 15-node scattered discretization
   `diskBenchmarkNodes` inhabiting `interiorCoreRegion`, `nearBoundaryRegion`, and
   `frontier poissonDisk` (`numInteriorNodes = 11`), unique 10-nearest-neighbour stencil
   `benchmarkCenterStencil` with invertible cubic PHS saddle-point matrix, and explicit
   $\delta N^\pm \in \{-1, 0, 1\}$ regime checks.

## Main declarations

* Interior nodes and error norms: `interiorNodes`, `mem_interiorNodes_iff`, `numInteriorNodes`,
  `signedPoissonError`, `signedLaplacianError`, `maxInteriorError`, `avgInteriorError`,
  `maxPoissonError`, `avgPoissonError`, `maxLaplacianError`, `avgLaplacianError`,
  `maxInteriorError_eq_sup'`, `exists_mem_interiorNodes_abs_eq_maxInteriorError`,
  `avgInteriorError_le_maxInteriorError`, `maxInteriorError_le_card_mul_avgInteriorError`.
* Global error coupling: `signedPoissonError_of_notMem_interior`,
  `poissonCollocationMatrix_mulVec_signedPoissonError`, `signedPoissonError_eq_neg_inv_mulVec`,
  `maxPoissonError_le_of_isUnit`.
* Signed-count indicator: `posErrorInteriorNodes`, `negErrorInteriorNodes`,
  `signedCountIndicator`, `deltaNPoiss`, `deltaNLap`, `signedCountIndicator_eq_avg_sign`,
  `signedCountIndicator_neg`, `signedCountIndicator_smul_pos`,
  `abs_signedCountIndicator_le_one_sub_two_min`, `abs_signedCountIndicator_le_one`,
  `signedCountIndicator_eq_one_iff`, `signedCountIndicator_eq_neg_one_iff`,
  `abs_signedCountIndicator_eq_one_iff`, `signedCountIndicator_eq_zero_iff`,
  `exists_pos_and_neg_of_signedCountIndicator_eq_zero`,
  `abs_signedCountIndicator_lt_one_iff_of_forall_ne_zero`.
* 15-node planar disk benchmark: `tenPointTriangularStencil`,
  `isPolyUnisolventOn_tenPointTriangularStencil`, `diskBenchmarkNodes`,
  `injective_diskBenchmarkNodes`, `diskBenchmarkNodes_mem_poissonDisk`,
  `numInteriorNodes_diskBenchmarkNodes`, `benchmarkCenterStencil`,
  `isNearestNeighbourStencil_benchmarkCenterStencil`,
  `isUnit_cubicPhsSaddleMatrix_benchmarkCenterStencil`,
  `signedCountIndicator_diskBenchmarkNodes_benchmarkMixedError`.

## Source correspondence

`paper.tex`:
* Section 2 (lines 68--82): `interiorNodes`, `numInteriorNodes`, `signedPoissonError`,
  `signedLaplacianError`, `maxInteriorError`, `avgInteriorError`, `maxPoissonError`,
  `avgPoissonError`, `maxLaplacianError`, `avgLaplacianError`.
* Section 2 (line 57) and Section 3 (lines 88--90): `signedPoissonError_of_notMem_interior`,
  `poissonCollocationMatrix_mulVec_signedPoissonError`, `signedPoissonError_eq_neg_inv_mulVec`,
  `maxPoissonError_le_of_isUnit`.
* Section 3 (Equation (8), lines 118--139, 143): `posErrorInteriorNodes`,
  `negErrorInteriorNodes`, `signedCountIndicator`, `deltaNPoiss`, `deltaNLap`,
  `signedCountIndicator_eq_avg_sign`, `abs_signedCountIndicator_le_one`,
  `signedCountIndicator_eq_one_iff`, `signedCountIndicator_eq_neg_one_iff`,
  `exists_pos_and_neg_of_signedCountIndicator_eq_zero`,
  `abs_signedCountIndicator_lt_one_iff_of_forall_ne_zero`.
-/

@[expose] public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2303_02252

/-! ### 1. Interior Nodes, Signed Pointwise Errors, and Max/Average Error Norms -/

section ErrorNorms

/-- Finite set of discretization node indices lying in the open disk `interior poissonDisk`. -/
noncomputable def interiorNodes {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) : Finset κ := by
  classical exact Finset.univ.filter fun i ↦ x i ∈ interior poissonDisk

/-- Definitional formula for `interiorNodes`. -/
theorem interiorNodes_def {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ (Fin 2)) :
    interiorNodes x = by classical exact Finset.univ.filter fun i ↦ x i ∈ interior poissonDisk :=
  rfl

/-- Membership characterization for `interiorNodes`. -/
theorem mem_interiorNodes_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} {i : κ} :
    i ∈ interiorNodes x ↔ x i ∈ interior poissonDisk := by
  rw [interiorNodes_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of discretization points strictly inside `interior poissonDisk`. -/
noncomputable def numInteriorNodes {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (interiorNodes x).card

/-- Definitional formula for `numInteriorNodes`. -/
theorem numInteriorNodes_def {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ (Fin 2)) :
    numInteriorNodes x = (interiorNodes x).card := rfl

/-- Positivity characterization for `numInteriorNodes`. -/
theorem numInteriorNodes_pos_iff {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ (Fin 2)) :
    0 < numInteriorNodes x ↔ (interiorNodes x).Nonempty := by
  rw [numInteriorNodes_def]
  exact Finset.card_pos

/-- Signed pointwise solution error $e_{\mathrm{poiss}}^\pm(\mathbf{x}_i) = \hat{u}_i - u_i$. -/
noncomputable def signedPoissonError {κ : Type*} (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) : ℝ :=
  uHat i - analyticSolution (x i)

/-- Definitional formula for `signedPoissonError`. -/
theorem signedPoissonError_def {κ : Type*} (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) :
    signedPoissonError uHat x = fun i ↦ uHat i - analyticSolution (x i) := rfl

/-- Pointwise evaluation of `signedPoissonError`. -/
@[simp, grind =]
theorem signedPoissonError_apply {κ : Type*} (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) :
    signedPoissonError uHat x i = uHat i - analyticSolution (x i) := rfl

/-- Signed pointwise Laplacian truncation error
$e_{\mathrm{lap}}^\pm(\mathbf{x}_i) = \tilde{\nabla}^2 u_i - f_i$. -/
noncomputable def signedLaplacianError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) : ℝ :=
  discreteCubicPhsLaplacian S x analyticSolution i - poissonForcing (x i)

/-- Definitional formula for `signedLaplacianError`. -/
theorem signedLaplacianError_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) :
    signedLaplacianError S x =
      fun i ↦ discreteCubicPhsLaplacian S x analyticSolution i - poissonForcing (x i) := rfl

/-- Pointwise evaluation of `signedLaplacianError`. -/
@[simp, grind =]
theorem signedLaplacianError_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) :
    signedLaplacianError S x i =
      discreteCubicPhsLaplacian S x analyticSolution i - poissonForcing (x i) := rfl

/-- Exact operator-residual form of `signedLaplacianError` using $\Delta u = f$. -/
theorem signedLaplacianError_eq_sub_laplacian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) :
    signedLaplacianError S x i =
      discreteCubicPhsLaplacian S x analyticSolution i - Δ analyticSolution (x i) := by
  rw [signedLaplacianError_apply, laplacian_analyticSolution]

/-- Maximum absolute error $\max_{\mathbf{x}_i \in \mathring{\Omega}} |e_i|$ over interior nodes. -/
noncomputable def maxInteriorError {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) : ℝ :=
  sSup ((fun i ↦ |e i|) '' (interiorNodes x : Set κ))

/-- Definitional formula for `maxInteriorError`. -/
theorem maxInteriorError_def {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    maxInteriorError x e = sSup ((fun i ↦ |e i|) '' (interiorNodes x : Set κ)) := rfl

/-- Average absolute error $\frac{1}{N_{\mathrm{int}}} \sum_{\mathbf{x}_i \in \mathring{\Omega}}
|e_i|$ over interior nodes. -/
noncomputable def avgInteriorError {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) : ℝ :=
  (∑ i ∈ interiorNodes x, |e i|) / (numInteriorNodes x : ℝ)

/-- Definitional formula for `avgInteriorError`. -/
theorem avgInteriorError_def {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    avgInteriorError x e = (∑ i ∈ interiorNodes x, |e i|) / (numInteriorNodes x : ℝ) := rfl

/-- Maximum interior absolute error $e_{\mathrm{poiss}}^{\mathrm{max}}$ of the approximate Poisson
solution. -/
noncomputable def maxPoissonError {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  maxInteriorError x (signedPoissonError uHat x)

/-- Definitional formula for `maxPoissonError`. -/
theorem maxPoissonError_def {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) :
    maxPoissonError uHat x = maxInteriorError x (signedPoissonError uHat x) := rfl

/-- Average interior absolute error $e_{\mathrm{poiss}}^{\mathrm{avg}}$ of the approximate Poisson
solution. -/
noncomputable def avgPoissonError {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  avgInteriorError x (signedPoissonError uHat x)

/-- Definitional formula for `avgPoissonError`. -/
theorem avgPoissonError_def {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) :
    avgPoissonError uHat x = avgInteriorError x (signedPoissonError uHat x) := rfl

/-- Maximum interior absolute error $e_{\mathrm{lap}}^{\mathrm{max}}$ of the discrete Laplacian
approximation. -/
noncomputable def maxLaplacianError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  maxInteriorError x (signedLaplacianError S x)

/-- Definitional formula for `maxLaplacianError`. -/
theorem maxLaplacianError_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) :
    maxLaplacianError S x = maxInteriorError x (signedLaplacianError S x) := rfl

/-- Average interior absolute error $e_{\mathrm{lap}}^{\mathrm{avg}}$ of the discrete Laplacian
approximation. -/
noncomputable def avgLaplacianError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  avgInteriorError x (signedLaplacianError S x)

/-- Definitional formula for `avgLaplacianError`. -/
theorem avgLaplacianError_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) :
    avgLaplacianError S x = avgInteriorError x (signedLaplacianError S x) := rfl

/-- Nonnegativity of `maxInteriorError`. -/
theorem maxInteriorError_nonneg {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    0 ≤ maxInteriorError x e := by
  rw [maxInteriorError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨i, -, rfl⟩
  exact abs_nonneg _

/-- Nonnegativity of `avgInteriorError`. -/
theorem avgInteriorError_nonneg {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    0 ≤ avgInteriorError x e := by
  rw [avgInteriorError_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Every interior node error magnitude is bounded by `maxInteriorError`. -/
theorem abs_le_maxInteriorError {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} {e : κ → ℝ} {i : κ} (hi : i ∈ interiorNodes x) :
    |e i| ≤ maxInteriorError x e := by
  rw [maxInteriorError_def]
  exact le_csSup ((interiorNodes x).finite_toSet.image _).bddAbove ⟨i, hi, rfl⟩

/-- Finite supremum characterization of `maxInteriorError` on nonempty interior node sets. -/
theorem maxInteriorError_eq_sup' {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    maxInteriorError x e = (interiorNodes x).sup' hInt (fun i ↦ |e i|) := by
  refine le_antisymm ?_ ?_
  · rw [maxInteriorError_def]
    refine csSup_le ((Finset.coe_nonempty.mpr hInt).image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.le_sup' (fun j ↦ |e j|) hi
  · exact Finset.sup'_le hInt _ fun i hi ↦ abs_le_maxInteriorError hi

/-- `maxInteriorError` is attained at an interior node whenever `interiorNodes x` is nonempty. -/
theorem exists_mem_interiorNodes_abs_eq_maxInteriorError {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    ∃ i ∈ interiorNodes x, |e i| = maxInteriorError x e := by
  obtain ⟨i, hi, himax⟩ := (interiorNodes x).exists_max_image (fun j ↦ |e j|) hInt
  refine ⟨i, hi, le_antisymm (abs_le_maxInteriorError hi) ?_⟩
  rw [maxInteriorError_def]
  refine csSup_le ((Finset.coe_nonempty.mpr hInt).image _) ?_
  rintro _ ⟨j, hj, rfl⟩
  exact himax j hj

/-- Norm comparison: average interior absolute error never exceeds maximum interior absolute
error. -/
theorem avgInteriorError_le_maxInteriorError {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    avgInteriorError x e ≤ maxInteriorError x e := by
  have hpos : (0 : ℝ) < (numInteriorNodes x : ℝ) :=
    Nat.cast_pos.mpr ((numInteriorNodes_pos_iff x).mpr hInt)
  rw [avgInteriorError_def, div_le_iff₀ hpos]
  calc
    ∑ i ∈ interiorNodes x, |e i| ≤ ∑ _i ∈ interiorNodes x, maxInteriorError x e :=
      Finset.sum_le_sum fun i hi ↦ abs_le_maxInteriorError hi
    _ = maxInteriorError x e * (numInteriorNodes x : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, numInteriorNodes_def, mul_comm]

/-- Reverse $\ell_\infty / \ell_1$ comparison on finite interior node sets:
`maxInteriorError x e ≤ numInteriorNodes x * avgInteriorError x e`. -/
theorem maxInteriorError_le_card_mul_avgInteriorError {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    maxInteriorError x e ≤ (numInteriorNodes x : ℝ) * avgInteriorError x e := by
  have hpos : (0 : ℝ) < (numInteriorNodes x : ℝ) :=
    Nat.cast_pos.mpr ((numInteriorNodes_pos_iff x).mpr hInt)
  obtain ⟨i₀, hi₀, heq⟩ := exists_mem_interiorNodes_abs_eq_maxInteriorError hInt e
  rw [avgInteriorError_def, mul_div_cancel₀ _ hpos.ne', ← heq]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (e j)) hi₀

/-- Vanishing characterization of `maxInteriorError`. -/
theorem maxInteriorError_eq_zero_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    maxInteriorError x e = 0 ↔ ∀ i ∈ interiorNodes x, e i = 0 := by
  constructor
  · intro hzero i hi
    have hle : |e i| ≤ 0 := (abs_le_maxInteriorError hi).trans hzero.le
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro hzero
    obtain ⟨i₀, hi₀, heq⟩ := exists_mem_interiorNodes_abs_eq_maxInteriorError hInt e
    rw [← heq, hzero i₀ hi₀, abs_zero]

/-- Vanishing characterization of `avgInteriorError`. -/
theorem avgInteriorError_eq_zero_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    avgInteriorError x e = 0 ↔ ∀ i ∈ interiorNodes x, e i = 0 := by
  have hpos : (0 : ℝ) < (numInteriorNodes x : ℝ) :=
    Nat.cast_pos.mpr ((numInteriorNodes_pos_iff x).mpr hInt)
  rw [avgInteriorError_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact ⟨fun h i hi ↦ abs_eq_zero.mp (h i hi), fun h i hi ↦ by rw [h i hi, abs_zero]⟩

/-- Nonnegativity of `maxPoissonError`. -/
theorem maxPoissonError_nonneg {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ maxPoissonError uHat x :=
  maxInteriorError_nonneg x (signedPoissonError uHat x)

/-- Nonnegativity of `avgPoissonError`. -/
theorem avgPoissonError_nonneg {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ avgPoissonError uHat x :=
  avgInteriorError_nonneg x (signedPoissonError uHat x)

/-- Average Poisson error never exceeds maximum Poisson error. -/
theorem avgPoissonError_le_maxPoissonError {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    avgPoissonError uHat x ≤ maxPoissonError uHat x :=
  avgInteriorError_le_maxInteriorError hInt (signedPoissonError uHat x)

/-- Nonnegativity of `maxLaplacianError`. -/
theorem maxLaplacianError_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ maxLaplacianError S x :=
  maxInteriorError_nonneg x (signedLaplacianError S x)

/-- Nonnegativity of `avgLaplacianError`. -/
theorem avgLaplacianError_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ avgLaplacianError S x :=
  avgInteriorError_nonneg x (signedLaplacianError S x)

/-- Average Laplacian error never exceeds maximum Laplacian error. -/
theorem avgLaplacianError_le_maxLaplacianError {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    avgLaplacianError S x ≤ maxLaplacianError S x :=
  avgInteriorError_le_maxInteriorError hInt (signedLaplacianError S x)

end ErrorNorms

/-! ### 2. Global Sparse Collocation Error Coupling -/

section CollocationCoupling

/-- Exact satisfaction of Dirichlet boundary conditions: at any non-interior node, any solution
`uHat` to the global collocation equation has zero signed Poisson error. -/
theorem signedPoissonError_of_notMem_interior {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)} {uHat : κ → ℝ}
    (hsol : poissonCollocationMatrix S x *ᵥ uHat = poissonCollocationRhs x)
    {i : κ} (hx : x i ∉ interior poissonDisk) :
    signedPoissonError uHat x i = 0 := by
  have hi := congrFun hsol i
  rw [poissonCollocationMatrix_mulVec_of_notMem_interior S x uHat hx,
    poissonCollocationRhs_of_notMem_interior x hx] at hi
  rw [signedPoissonError_apply, hi, sub_self]

/-- **Exact global collocation error coupling**: for any solution `uHat` to
`poissonCollocationMatrix S x *ᵥ uHat = poissonCollocationRhs x`, applying the global collocation
matrix to `signedPoissonError uHat x` yields `-signedLaplacianError S x` on interior nodes and `0`
on boundary nodes. -/
theorem poissonCollocationMatrix_mulVec_signedPoissonError {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)} {uHat : κ → ℝ}
    (hsol : poissonCollocationMatrix S x *ᵥ uHat = poissonCollocationRhs x) :
    poissonCollocationMatrix S x *ᵥ signedPoissonError uHat x =
      fun i ↦ if i ∈ interiorNodes x then -signedLaplacianError S x i else 0 := by
  ext i
  by_cases hi : i ∈ interiorNodes x
  · have hx : x i ∈ interior poissonDisk := mem_interiorNodes_iff.mp hi
    have hrow := congrFun hsol i
    rw [poissonCollocationMatrix_mulVec_of_mem_interior S x uHat hx,
      poissonCollocationRhs_of_mem_interior x hx] at hrow
    rw [poissonCollocationMatrix_mulVec_of_mem_interior S x (signedPoissonError uHat x) hx]
    split_ifs
    simp_rw [signedPoissonError_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hrow, ← discreteCubicPhsLaplacian_def S x analyticSolution i, signedLaplacianError_apply]
    ring
  · have hx : x i ∉ interior poissonDisk := fun h ↦ hi (mem_interiorNodes_iff.mpr h)
    rw [poissonCollocationMatrix_mulVec_of_notMem_interior S x (signedPoissonError uHat x) hx,
      signedPoissonError_of_notMem_interior hsol hx]
    split_ifs
    rfl

/-- **Inverse representation of the global solution error**: when `poissonCollocationMatrix S x`
is invertible, `signedPoissonError uHat x` equals the negative inverse matrix action on the
interior-supported Laplacian truncation error. -/
theorem signedPoissonError_eq_neg_inv_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)} {uHat : κ → ℝ}
    (hA : IsUnit (poissonCollocationMatrix S x))
    (hsol : poissonCollocationMatrix S x *ᵥ uHat = poissonCollocationRhs x) :
    signedPoissonError uHat x =
      -((poissonCollocationMatrix S x)⁻¹ *ᵥ
        fun i ↦ if i ∈ interiorNodes x then signedLaplacianError S x i else 0) := by
  have heq := poissonCollocationMatrix_mulVec_signedPoissonError hsol
  have hrhs :
      (fun i ↦ if i ∈ interiorNodes x then -signedLaplacianError S x i else 0) =
        -(fun i ↦ if i ∈ interiorNodes x then signedLaplacianError S x i else 0) := by
    ext i
    by_cases hi : i ∈ interiorNodes x <;> simp [hi]
  rw [hrhs] at heq
  have hmul := congrArg ((poissonCollocationMatrix S x)⁻¹ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec,
    Matrix.mulVec_neg] at hmul
  exact hmul

/-- **Stability bound coupling $e_{\mathrm{poiss}}^{\mathrm{max}}$ to
$e_{\mathrm{lap}}^{\mathrm{max}}$**: if every interior row of `(poissonCollocationMatrix S x)⁻¹`
has interior $\ell_1$-norm at most `C`, then
`maxPoissonError uHat x ≤ C * maxLaplacianError S x`. -/
theorem maxPoissonError_le_of_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)} {uHat : κ → ℝ}
    (hInt : (interiorNodes x).Nonempty)
    (hA : IsUnit (poissonCollocationMatrix S x))
    (hsol : poissonCollocationMatrix S x *ᵥ uHat = poissonCollocationRhs x)
    {C : ℝ}
    (hC : ∀ i ∈ interiorNodes x,
      ∑ j ∈ interiorNodes x, |(poissonCollocationMatrix S x)⁻¹ i j| ≤ C) :
    maxPoissonError uHat x ≤ C * maxLaplacianError S x := by
  obtain ⟨i₀, hi₀, heq⟩ := exists_mem_interiorNodes_abs_eq_maxInteriorError hInt
    (signedPoissonError uHat x)
  rw [maxPoissonError_def, ← heq]
  have herr := congrFun (signedPoissonError_eq_neg_inv_mulVec hA hsol) i₀
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct] at herr
  have hsum :
      (∑ j : κ, (poissonCollocationMatrix S x)⁻¹ i₀ j *
        (if j ∈ interiorNodes x then signedLaplacianError S x j else 0)) =
        ∑ j ∈ interiorNodes x,
          (poissonCollocationMatrix S x)⁻¹ i₀ j * signedLaplacianError S x j := by
    symm
    calc
      ∑ j ∈ interiorNodes x, (poissonCollocationMatrix S x)⁻¹ i₀ j * signedLaplacianError S x j
          = ∑ j ∈ interiorNodes x,
              if j ∈ interiorNodes x then
                (poissonCollocationMatrix S x)⁻¹ i₀ j * signedLaplacianError S x j
              else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [hj]
      _ = ∑ j : κ,
            if j ∈ interiorNodes x then
              (poissonCollocationMatrix S x)⁻¹ i₀ j * signedLaplacianError S x j
            else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp [hj]
      _ = ∑ j : κ, (poissonCollocationMatrix S x)⁻¹ i₀ j *
            (if j ∈ interiorNodes x then signedLaplacianError S x j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
  rw [herr, abs_neg, hsum]
  calc
    |∑ j ∈ interiorNodes x, (poissonCollocationMatrix S x)⁻¹ i₀ j * signedLaplacianError S x j|
        ≤ ∑ j ∈ interiorNodes x,
            |(poissonCollocationMatrix S x)⁻¹ i₀ j * signedLaplacianError S x j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ interiorNodes x,
          |(poissonCollocationMatrix S x)⁻¹ i₀ j| * |signedLaplacianError S x j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j ∈ interiorNodes x,
          |(poissonCollocationMatrix S x)⁻¹ i₀ j| * maxLaplacianError S x := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (abs_le_maxInteriorError hj) (abs_nonneg _)
    _ = (∑ j ∈ interiorNodes x, |(poissonCollocationMatrix S x)⁻¹ i₀ j|) * maxLaplacianError S x :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ C * maxLaplacianError S x :=
          mul_le_mul_of_nonneg_right (hC i₀ hi₀) (maxLaplacianError_nonneg S x)

end CollocationCoupling

/-! ### 3. The Signed-Count Error Indicator $\delta N^\pm$ -/

section SignedCountIndicator

/-- Subset of interior node indices where the nodal error `e` is strictly positive. -/
noncomputable def posErrorInteriorNodes {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) : Finset κ := by
  classical exact (interiorNodes x).filter fun i ↦ 0 < e i

/-- Definitional formula for `posErrorInteriorNodes`. -/
theorem posErrorInteriorNodes_def {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    posErrorInteriorNodes x e = by classical exact (interiorNodes x).filter fun i ↦ 0 < e i := rfl

/-- Membership characterization for `posErrorInteriorNodes`. -/
@[simp, grind =]
theorem mem_posErrorInteriorNodes_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} {e : κ → ℝ} {i : κ} :
    i ∈ posErrorInteriorNodes x e ↔ i ∈ interiorNodes x ∧ 0 < e i := by
  rw [posErrorInteriorNodes_def]
  simp only [Finset.mem_filter]

/-- Subset of interior node indices where the nodal error `e` is strictly negative. -/
noncomputable def negErrorInteriorNodes {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) : Finset κ := by
  classical exact (interiorNodes x).filter fun i ↦ e i < 0

/-- Definitional formula for `negErrorInteriorNodes`. -/
theorem negErrorInteriorNodes_def {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    negErrorInteriorNodes x e = by classical exact (interiorNodes x).filter fun i ↦ e i < 0 := rfl

/-- Membership characterization for `negErrorInteriorNodes`. -/
@[simp, grind =]
theorem mem_negErrorInteriorNodes_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} {e : κ → ℝ} {i : κ} :
    i ∈ negErrorInteriorNodes x e ↔ i ∈ interiorNodes x ∧ e i < 0 := by
  rw [negErrorInteriorNodes_def]
  simp only [Finset.mem_filter]

private lemma posErrorInteriorNodes_neg {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    posErrorInteriorNodes x (-e) = negErrorInteriorNodes x e := by
  ext i
  simp

private lemma negErrorInteriorNodes_neg {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    negErrorInteriorNodes x (-e) = posErrorInteriorNodes x e := by
  ext i
  simp

private lemma posErrorInteriorNodes_smul_pos {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) (e : κ → ℝ) :
    posErrorInteriorNodes x (c • e) = posErrorInteriorNodes x e := by
  ext i
  simp [mul_pos_iff_of_pos_left hc]

private lemma negErrorInteriorNodes_smul_pos {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) (e : κ → ℝ) :
    negErrorInteriorNodes x (c • e) = negErrorInteriorNodes x e := by
  ext i
  simp only [mem_negErrorInteriorNodes_iff, Pi.smul_apply, smul_eq_mul, and_congr_right_iff]
  intro _
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Signed-count error indicator $\delta N^\pm = \frac{1}{N_{\mathrm{int}}}
(|\{\mathbf{x}_i \in \mathring{\Omega} : e_i > 0\}| -
|\{\mathbf{x}_i \in \mathring{\Omega} : e_i < 0\}|)$. -/
noncomputable def signedCountIndicator {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) : ℝ :=
  (((posErrorInteriorNodes x e).card : ℝ) - ((negErrorInteriorNodes x e).card : ℝ)) /
    (numInteriorNodes x : ℝ)

/-- Definitional formula for `signedCountIndicator`. -/
theorem signedCountIndicator_def {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    signedCountIndicator x e =
      (((posErrorInteriorNodes x e).card : ℝ) - ((negErrorInteriorNodes x e).card : ℝ)) /
        (numInteriorNodes x : ℝ) := rfl

/-- Signed-count error indicator $\delta N_{\mathrm{poiss}}^\pm$ for the Poisson solution error. -/
noncomputable def deltaNPoiss {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedCountIndicator x (signedPoissonError uHat x)

/-- Definitional formula for `deltaNPoiss`. -/
theorem deltaNPoiss_def {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) :
    deltaNPoiss uHat x = signedCountIndicator x (signedPoissonError uHat x) := rfl

/-- Signed-count error indicator $\delta N_{\mathrm{lap}}^\pm$ for the discrete Laplacian error. -/
noncomputable def deltaNLap {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signedCountIndicator x (signedLaplacianError S x)

/-- Definitional formula for `deltaNLap`. -/
theorem deltaNLap_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) :
    deltaNLap S x = signedCountIndicator x (signedLaplacianError S x) := rfl

/-- **Average-sign identity**: $\delta N^\pm$ equals the arithmetic mean of `Real.sign (e i)`
over `interiorNodes x`. -/
theorem signedCountIndicator_eq_avg_sign {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    signedCountIndicator x e =
      (∑ i ∈ interiorNodes x, Real.sign (e i)) / (numInteriorNodes x : ℝ) := by
  classical
  have hsign : ∀ i : κ, Real.sign (e i) =
      (if 0 < e i then (1 : ℝ) else 0) - (if e i < 0 then (1 : ℝ) else 0) := fun i ↦ by
    obtain hn | hz | hp := lt_trichotomy (e i) (0 : ℝ)
    · rw [Real.sign_of_neg hn, ite_eq_right hn.not_gt, ite_eq_left hn, zero_sub]
    · rw [hz, Real.sign_zero, ite_eq_right (lt_irrefl _), sub_zero]
    · rw [Real.sign_of_pos hp, ite_eq_left hp, ite_eq_right hp.not_gt, sub_zero]
  have hsum : (∑ i ∈ interiorNodes x, Real.sign (e i)) =
      ((posErrorInteriorNodes x e).card : ℝ) - ((negErrorInteriorNodes x e).card : ℝ) := by
    simp_rw [hsign, Finset.sum_sub_distrib, Finset.sum_boole, posErrorInteriorNodes_def,
      negErrorInteriorNodes_def]
  rw [signedCountIndicator_def, hsum]

/-- **Antisymmetry under sign flip**: negating the error negates `signedCountIndicator`. -/
@[simp, grind =]
theorem signedCountIndicator_neg {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    signedCountIndicator x (-e) = -signedCountIndicator x e := by
  rw [signedCountIndicator_def, signedCountIndicator_def, posErrorInteriorNodes_neg,
    negErrorInteriorNodes_neg]
  ring

/-- **Positive-scale invariance**: multiplying the error by a strictly positive scalar leaves
`signedCountIndicator` unchanged. -/
theorem signedCountIndicator_smul_pos {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) (e : κ → ℝ) :
    signedCountIndicator x (c • e) = signedCountIndicator x e := by
  rw [signedCountIndicator_def, signedCountIndicator_def, posErrorInteriorNodes_smul_pos x hc,
    negErrorInteriorNodes_smul_pos x hc]

/-- Disjointness of `posErrorInteriorNodes` and `negErrorInteriorNodes`. -/
theorem disjoint_posErrorInteriorNodes_negErrorInteriorNodes {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    Disjoint (posErrorInteriorNodes x e) (negErrorInteriorNodes x e) := by
  rw [Finset.disjoint_left]
  intro i hp hn
  have hpos := (mem_posErrorInteriorNodes_iff.mp hp).2
  have hneg := (mem_negErrorInteriorNodes_iff.mp hn).2
  linarith

/-- Total count of positive and negative interior error nodes is at most `numInteriorNodes x`. -/
theorem card_pos_add_card_neg_le_numInteriorNodes {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (e : κ → ℝ) :
    (posErrorInteriorNodes x e).card + (negErrorInteriorNodes x e).card ≤ numInteriorNodes x := by
  classical
  have hsub : posErrorInteriorNodes x e ∪ negErrorInteriorNodes x e ⊆ interiorNodes x := by
    intro i hi
    rcases Finset.mem_union.mp hi with hp | hn
    · exact (mem_posErrorInteriorNodes_iff.mp hp).1
    · exact (mem_negErrorInteriorNodes_iff.mp hn).1
  rw [← Finset.card_union_of_disjoint
    (disjoint_posErrorInteriorNodes_negErrorInteriorNodes x e), numInteriorNodes_def]
  exact Finset.card_le_card hsub

/-- **Quantitative sign-cancellation bound**:
`|\delta N^\pm| \le 1 - 2 \min(N_+, N_-) / N_{\mathrm{int}}`. -/
theorem abs_signedCountIndicator_le_one_sub_two_min {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    |signedCountIndicator x e| ≤
      1 - (2 * (min (posErrorInteriorNodes x e).card (negErrorInteriorNodes x e).card : ℝ)) /
        (numInteriorNodes x : ℝ) := by
  have hpos : (0 : ℝ) < (numInteriorNodes x : ℝ) :=
    Nat.cast_pos.mpr ((numInteriorNodes_pos_iff x).mpr hInt)
  have hbud : ((posErrorInteriorNodes x e).card : ℝ) +
      ((negErrorInteriorNodes x e).card : ℝ) ≤ (numInteriorNodes x : ℝ) := by
    exact_mod_cast card_pos_add_card_neg_le_numInteriorNodes x e
  have hm1 : (min (posErrorInteriorNodes x e).card (negErrorInteriorNodes x e).card : ℝ) ≤
      (posErrorInteriorNodes x e).card := by
    exact_mod_cast Nat.min_le_left _ _
  have hm2 : (min (posErrorInteriorNodes x e).card (negErrorInteriorNodes x e).card : ℝ) ≤
      (negErrorInteriorNodes x e).card := by
    exact_mod_cast Nat.min_le_right _ _
  have habs : |((posErrorInteriorNodes x e).card : ℝ) -
      ((negErrorInteriorNodes x e).card : ℝ)| ≤
      (numInteriorNodes x : ℝ) -
        2 * (min (posErrorInteriorNodes x e).card (negErrorInteriorNodes x e).card : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  rw [signedCountIndicator_def, abs_div, abs_of_pos hpos]
  calc
    |((posErrorInteriorNodes x e).card : ℝ) - ((negErrorInteriorNodes x e).card : ℝ)| /
        (numInteriorNodes x : ℝ)
        ≤ ((numInteriorNodes x : ℝ) -
            2 * (min (posErrorInteriorNodes x e).card (negErrorInteriorNodes x e).card : ℝ)) /
            (numInteriorNodes x : ℝ) :=
          div_le_div_of_nonneg_right habs hpos.le
    _ = 1 - (2 * (min (posErrorInteriorNodes x e).card
          (negErrorInteriorNodes x e).card : ℝ)) / (numInteriorNodes x : ℝ) := by
          rw [sub_div, div_self hpos.ne']

/-- **Sharp $[-1, 1]$ magnitude bound**: $|\delta N^\pm| \le 1$. -/
theorem abs_signedCountIndicator_le_one {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    |signedCountIndicator x e| ≤ 1 := by
  have h := abs_signedCountIndicator_le_one_sub_two_min hInt e
  have hnonneg :
      0 ≤ (2 * (min (posErrorInteriorNodes x e).card
        (negErrorInteriorNodes x e).card : ℝ)) / (numInteriorNodes x : ℝ) := by
    positivity
  linarith

/-- Enclosure $\delta N^\pm \in [-1, 1]$. -/
theorem signedCountIndicator_mem_Icc {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    signedCountIndicator x e ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_signedCountIndicator_le_one hInt e)

/-- **Sharp positive-sign characterization**: $\delta N^\pm = 1$ if and only if the error is
strictly positive at every interior node. -/
theorem signedCountIndicator_eq_one_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    signedCountIndicator x e = 1 ↔ ∀ i ∈ interiorNodes x, 0 < e i := by
  have hpos : (0 : ℝ) < (numInteriorNodes x : ℝ) :=
    Nat.cast_pos.mpr ((numInteriorNodes_pos_iff x).mpr hInt)
  have hbud : ((posErrorInteriorNodes x e).card : ℝ) +
      ((negErrorInteriorNodes x e).card : ℝ) ≤ (numInteriorNodes x : ℝ) := by
    exact_mod_cast card_pos_add_card_neg_le_numInteriorNodes x e
  constructor
  · intro heq i hi
    rw [signedCountIndicator_def, div_eq_one_iff_eq hpos.ne'] at heq
    have hneg_zero : ((negErrorInteriorNodes x e).card : ℝ) = 0 := by linarith
    have hpos_card : (posErrorInteriorNodes x e).card = (interiorNodes x).card := by
      rw [numInteriorNodes_def] at heq
      have hr : ((posErrorInteriorNodes x e).card : ℝ) = ((interiorNodes x).card : ℝ) := by
        linarith
      exact Nat.cast_injective hr
    have hsub : posErrorInteriorNodes x e ⊆ interiorNodes x := fun j hj ↦
      (mem_posErrorInteriorNodes_iff.mp hj).1
    have hset : posErrorInteriorNodes x e = interiorNodes x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hpos_card])
    exact (mem_posErrorInteriorNodes_iff.mp (hset ▸ hi)).2
  · intro hall
    have hpos_set : posErrorInteriorNodes x e = interiorNodes x := by
      ext i
      rw [mem_posErrorInteriorNodes_iff]
      exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, hall i hi⟩⟩
    have hneg_set : negErrorInteriorNodes x e = ∅ := by
      ext i
      simp only [mem_negErrorInteriorNodes_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hi
      exact (hall i hi).le
    rw [signedCountIndicator_def, hpos_set, hneg_set, Finset.card_empty, Nat.cast_zero,
      sub_zero, ← numInteriorNodes_def, div_self hpos.ne']

/-- **Sharp negative-sign characterization**: $\delta N^\pm = -1$ if and only if the error is
strictly negative at every interior node. -/
theorem signedCountIndicator_eq_neg_one_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    signedCountIndicator x e = -1 ↔ ∀ i ∈ interiorNodes x, e i < 0 := by
  have h := signedCountIndicator_eq_one_iff hInt (-e)
  rw [signedCountIndicator_neg, neg_eq_iff_eq_neg] at h
  refine h.trans ⟨fun h1 i hi ↦ ?_, fun h1 i hi ↦ ?_⟩
  · simpa [neg_pos] using h1 i hi
  · simpa [neg_pos] using h1 i hi

/-- **Sharp constant-sign characterization**: $|\delta N^\pm| = 1$ if and only if the error has
constant strict sign across all interior nodes. -/
theorem abs_signedCountIndicator_eq_one_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    |signedCountIndicator x e| = 1 ↔
      (∀ i ∈ interiorNodes x, 0 < e i) ∨ (∀ i ∈ interiorNodes x, e i < 0) := by
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), signedCountIndicator_eq_one_iff hInt e,
    signedCountIndicator_eq_neg_one_iff hInt e]

/-- **Root characterization of $\delta N^\pm$**: $\delta N^\pm = 0$ if and only if the numbers of
positive-error and negative-error interior nodes are equal. -/
theorem signedCountIndicator_eq_zero_iff {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) (e : κ → ℝ) :
    signedCountIndicator x e = 0 ↔
      (posErrorInteriorNodes x e).card = (negErrorInteriorNodes x e).card := by
  have hpos : (0 : ℝ) < (numInteriorNodes x : ℝ) :=
    Nat.cast_pos.mpr ((numInteriorNodes_pos_iff x).mpr hInt)
  rw [signedCountIndicator_def, div_eq_zero_iff, or_iff_left hpos.ne', sub_eq_zero]
  exact Nat.cast_inj

/-- **Mixed-sign witness at a non-degenerate root**: if $\delta N^\pm = 0$ and the maximum interior
error is strictly positive, then both positive and negative error signs occur in the interior. -/
theorem exists_pos_and_neg_of_signedCountIndicator_eq_zero {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} {e : κ → ℝ}
    (hsig : signedCountIndicator x e = 0) (hmax : 0 < maxInteriorError x e) :
    (∃ i ∈ interiorNodes x, 0 < e i) ∧ (∃ j ∈ interiorNodes x, e j < 0) := by
  have hInt : (interiorNodes x).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [maxInteriorError_def, h] at hmax
  have hcard : (posErrorInteriorNodes x e).card = (negErrorInteriorNodes x e).card :=
    (signedCountIndicator_eq_zero_iff hInt e).mp hsig
  obtain ⟨i₀, hi₀, heq⟩ := exists_mem_interiorNodes_abs_eq_maxInteriorError hInt e
  have hne : e i₀ ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at heq
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi₀_neg : i₀ ∈ negErrorInteriorNodes x e :=
      mem_negErrorInteriorNodes_iff.mpr ⟨hi₀, hlt⟩
    have hpos_card : 0 < (posErrorInteriorNodes x e).card := by
      rw [hcard]
      exact Finset.card_pos.mpr ⟨i₀, hi₀_neg⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_card
    exact ⟨⟨i, (mem_posErrorInteriorNodes_iff.mp hi).1, (mem_posErrorInteriorNodes_iff.mp hi).2⟩,
      ⟨i₀, hi₀, hlt⟩⟩
  · have hi₀_pos : i₀ ∈ posErrorInteriorNodes x e :=
      mem_posErrorInteriorNodes_iff.mpr ⟨hi₀, hgt⟩
    have hneg_card : 0 < (negErrorInteriorNodes x e).card := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨i₀, hi₀_pos⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hneg_card
    exact ⟨⟨i₀, hi₀, hgt⟩,
      ⟨j, (mem_negErrorInteriorNodes_iff.mp hj).1, (mem_negErrorInteriorNodes_iff.mp hj).2⟩⟩

/-- **Strict magnitude drop under mixed signs**: when the error is nonzero on every interior node,
$|\delta N^\pm| < 1$ if and only if both positive and negative interior errors occur. -/
theorem abs_signedCountIndicator_lt_one_iff_of_forall_ne_zero {κ : Type*} [Fintype κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) {e : κ → ℝ}
    (hne : ∀ i ∈ interiorNodes x, e i ≠ 0) :
    |signedCountIndicator x e| < 1 ↔
      (∃ i ∈ interiorNodes x, 0 < e i) ∧ (∃ j ∈ interiorNodes x, e j < 0) := by
  have hle : |signedCountIndicator x e| ≤ 1 := abs_signedCountIndicator_le_one hInt e
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, abs_signedCountIndicator_eq_one_iff hInt e,
    not_or]
  push Not
  constructor
  · rintro ⟨⟨j, hj, hjle⟩, ⟨i, hi, hile⟩⟩
    exact ⟨⟨i, hi, lt_of_le_of_ne hile (hne i hi).symm⟩,
      ⟨j, hj, lt_of_le_of_ne hjle (hne j hj)⟩⟩
  · rintro ⟨⟨i, hi, hipos⟩, ⟨j, hj, hjneg⟩⟩
    exact ⟨⟨j, hj, hjneg.le⟩, ⟨i, hi, hipos.le⟩⟩

/-- Sharp $[-1, 1]$ bound for $\delta N_{\mathrm{poiss}}^\pm$. -/
theorem abs_deltaNPoiss_le_one {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    |deltaNPoiss uHat x| ≤ 1 :=
  abs_signedCountIndicator_le_one hInt (signedPoissonError uHat x)

/-- Sharp $[-1, 1]$ bound for $\delta N_{\mathrm{lap}}^\pm$. -/
theorem abs_deltaNLap_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    |deltaNLap S x| ≤ 1 :=
  abs_signedCountIndicator_le_one hInt (signedLaplacianError S x)

/-- Constant-positive-sign characterization for $\delta N_{\mathrm{poiss}}^\pm$. -/
theorem deltaNPoiss_eq_one_iff {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    deltaNPoiss uHat x = 1 ↔ ∀ i ∈ interiorNodes x, 0 < signedPoissonError uHat x i :=
  signedCountIndicator_eq_one_iff hInt (signedPoissonError uHat x)

/-- Constant-negative-sign characterization for $\delta N_{\mathrm{poiss}}^\pm$. -/
theorem deltaNPoiss_eq_neg_one_iff {κ : Type*} [Fintype κ] (uHat : κ → ℝ)
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    deltaNPoiss uHat x = -1 ↔ ∀ i ∈ interiorNodes x, signedPoissonError uHat x i < 0 :=
  signedCountIndicator_eq_neg_one_iff hInt (signedPoissonError uHat x)

/-- Constant-positive-sign characterization for $\delta N_{\mathrm{lap}}^\pm$. -/
theorem deltaNLap_eq_one_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    deltaNLap S x = 1 ↔ ∀ i ∈ interiorNodes x, 0 < signedLaplacianError S x i :=
  signedCountIndicator_eq_one_iff hInt (signedLaplacianError S x)

/-- Constant-negative-sign characterization for $\delta N_{\mathrm{lap}}^\pm$. -/
theorem deltaNLap_eq_neg_one_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) {x : κ → EuclideanSpace ℝ (Fin 2)} (hInt : (interiorNodes x).Nonempty) :
    deltaNLap S x = -1 ↔ ∀ i ∈ interiorNodes x, signedLaplacianError S x i < 0 :=
  signedCountIndicator_eq_neg_one_iff hInt (signedLaplacianError S x)

/-- Mixed-sign witness at a non-degenerate root of $\delta N_{\mathrm{poiss}}^\pm$. -/
theorem exists_pos_and_neg_of_deltaNPoiss_eq_zero {κ : Type*} [Fintype κ]
    {uHat : κ → ℝ} {x : κ → EuclideanSpace ℝ (Fin 2)}
    (hsig : deltaNPoiss uHat x = 0) (hmax : 0 < maxPoissonError uHat x) :
    (∃ i ∈ interiorNodes x, 0 < signedPoissonError uHat x i) ∧
      (∃ j ∈ interiorNodes x, signedPoissonError uHat x j < 0) :=
  exists_pos_and_neg_of_signedCountIndicator_eq_zero hsig hmax

/-- Mixed-sign witness at a non-degenerate root of $\delta N_{\mathrm{lap}}^\pm$. -/
theorem exists_pos_and_neg_of_deltaNLap_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)}
    (hsig : deltaNLap S x = 0) (hmax : 0 < maxLaplacianError S x) :
    (∃ i ∈ interiorNodes x, 0 < signedLaplacianError S x i) ∧
      (∃ j ∈ interiorNodes x, signedLaplacianError S x j < 0) :=
  exists_pos_and_neg_of_signedCountIndicator_eq_zero hsig hmax

end SignedCountIndicator

/-! ### 4. Concrete Non-Degenerate 2D Intended-Domain Witness in `poissonDisk` -/

section BenchmarkWitness

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Standard 10-point triangular lattice stencil in $\mathbb{R}^2$ enumerating $(a, b) \in
\mathbb{N}^2$ with $a + b \le 3$, unisolvent for bivariate cubic polynomials. -/
noncomputable def tenPointTriangularStencil : Fin 10 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[0, 0]
  | ⟨1, _⟩ => !₂[1, 0]
  | ⟨2, _⟩ => !₂[2, 0]
  | ⟨3, _⟩ => !₂[3, 0]
  | ⟨4, _⟩ => !₂[0, 1]
  | ⟨5, _⟩ => !₂[1, 1]
  | ⟨6, _⟩ => !₂[2, 1]
  | ⟨7, _⟩ => !₂[0, 2]
  | ⟨8, _⟩ => !₂[1, 2]
  | ⟨9, _⟩ => !₂[0, 3]

/-- Definitional formula for `tenPointTriangularStencil`. -/
theorem tenPointTriangularStencil_def :
    tenPointTriangularStencil = fun k : Fin 10 ↦
      match k with
      | ⟨0, _⟩ => !₂[0, 0]
      | ⟨1, _⟩ => !₂[1, 0]
      | ⟨2, _⟩ => !₂[2, 0]
      | ⟨3, _⟩ => !₂[3, 0]
      | ⟨4, _⟩ => !₂[0, 1]
      | ⟨5, _⟩ => !₂[1, 1]
      | ⟨6, _⟩ => !₂[2, 1]
      | ⟨7, _⟩ => !₂[0, 2]
      | ⟨8, _⟩ => !₂[1, 2]
      | ⟨9, _⟩ => !₂[0, 3] := by
  ext k j
  fin_cases k <;> fin_cases j <;> rfl

/-- The 10 lattice nodes of `tenPointTriangularStencil` are pairwise distinct. -/
theorem injective_tenPointTriangularStencil : Function.Injective tenPointTriangularStencil := by
  intro a b hab
  have hpair : tenPointTriangularStencil a 0 = tenPointTriangularStencil b 0 ∧
      tenPointTriangularStencil a 1 = tenPointTriangularStencil b 1 :=
    ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab,
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab⟩
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | (exfalso
       simp only [tenPointTriangularStencil_def, Matrix.cons_val_zero, Matrix.cons_val_one,
         true_and, and_true] at hpair
       norm_num at hpair)

private def tenLatticeIndex : Fin 10 → MvPolynomial.PrincipalLattice 2 3
  | ⟨0, _⟩ => ⟨![0, 0], by decide⟩
  | ⟨1, _⟩ => ⟨![1, 0], by decide⟩
  | ⟨2, _⟩ => ⟨![2, 0], by decide⟩
  | ⟨3, _⟩ => ⟨![3, 0], by decide⟩
  | ⟨4, _⟩ => ⟨![0, 1], by decide⟩
  | ⟨5, _⟩ => ⟨![1, 1], by decide⟩
  | ⟨6, _⟩ => ⟨![2, 1], by decide⟩
  | ⟨7, _⟩ => ⟨![0, 2], by decide⟩
  | ⟨8, _⟩ => ⟨![1, 2], by decide⟩
  | ⟨9, _⟩ => ⟨![0, 3], by decide⟩

private lemma tenLatticeIndex_bijective : Function.Bijective tenLatticeIndex := by
  constructor
  · intro i j hij
    have hpair : (tenLatticeIndex i).1 0 = (tenLatticeIndex j).1 0 ∧
        (tenLatticeIndex i).1 1 = (tenLatticeIndex j).1 1 :=
      ⟨congrFun (congrArg Subtype.val hij) 0, congrFun (congrArg Subtype.val hij) 1⟩
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso
         simp only [tenLatticeIndex, Matrix.cons_val_zero, Matrix.cons_val_one, true_and,
           and_true] at hpair
         norm_num at hpair)
  · intro α
    have hsum : α.1 0 + α.1 1 ≤ 3 := by simpa [Fin.sum_univ_two] using α.2
    have h0_le : α.1 0 ≤ 3 := by omega
    have h1_le : α.1 1 ≤ 3 := by omega
    interval_cases h0 : α.1 0 <;> interval_cases h1 : α.1 1 <;> try omega
    · refine ⟨0, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨4, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨7, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨9, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨1, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨5, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨8, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨2, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨6, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩
    · refine ⟨3, Subtype.ext (by ext j; fin_cases j <;> simp [tenLatticeIndex, h0, h1])⟩

/-- **Cubic polynomial unisolvency on the 10-point triangular lattice**:
`tenPointTriangularStencil` is unisolvent for bivariate polynomials of total degree at most `3`. -/
theorem isPolyUnisolventOn_tenPointTriangularStencil :
    RadialBasis.IsPolyUnisolventOn 2 3 tenPointTriangularStencil := by
  rw [RadialBasis.isPolyUnisolventOn_iff]
  intro p hp hvan
  let a : MvPolynomial.PrincipalLattice 2 3 → ℝ := (RadialBasis.euclideanPolyBasis 2 3).repr ⟨p, hp⟩
  have hp_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = ∑ α : MvPolynomial.PrincipalLattice 2 3,
        a α * RadialBasis.euclideanMonomial 2 α.1 z := fun z ↦ by
    have hrepr := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace 2 3))
      ((RadialBasis.euclideanPolyBasis 2 3).sum_repr ⟨p, hp⟩)
    simpa only [Submodule.subtype_apply, map_sum, map_smul, RadialBasis.coe_euclideanPolyBasis,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hrepr z).symm
  let e : Fin 10 ≃ MvPolynomial.PrincipalLattice 2 3 :=
    Equiv.ofBijective tenLatticeIndex tenLatticeIndex_bijective
  have hp_expand : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = ∑ k : Fin 10, a (tenLatticeIndex k) *
        RadialBasis.euclideanMonomial 2 (tenLatticeIndex k).1 z := fun z ↦ by
    rw [hp_eq z]
    symm
    exact Fintype.sum_equiv e _ _ fun k ↦ rfl
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  have hp_poly : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = a (tenLatticeIndex 0) +
        a (tenLatticeIndex 1) * z 0 +
        a (tenLatticeIndex 2) * (z 0) ^ 2 +
        a (tenLatticeIndex 3) * (z 0) ^ 3 +
        a (tenLatticeIndex 4) * z 1 +
        a (tenLatticeIndex 5) * (z 0 * z 1) +
        a (tenLatticeIndex 6) * ((z 0) ^ 2 * z 1) +
        a (tenLatticeIndex 7) * (z 1) ^ 2 +
        a (tenLatticeIndex 8) * (z 0 * (z 1) ^ 2) +
        a (tenLatticeIndex 9) * (z 1) ^ 3 := fun z ↦ by
    rw [hp_expand z, huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, tenLatticeIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one, mul_one]
    ring
  have h0 := (hp_poly (tenPointTriangularStencil 0)).symm.trans (hvan 0)
  have h1 := (hp_poly (tenPointTriangularStencil 1)).symm.trans (hvan 1)
  have h2 := (hp_poly (tenPointTriangularStencil 2)).symm.trans (hvan 2)
  have h3 := (hp_poly (tenPointTriangularStencil 3)).symm.trans (hvan 3)
  have h4 := (hp_poly (tenPointTriangularStencil 4)).symm.trans (hvan 4)
  have h5 := (hp_poly (tenPointTriangularStencil 5)).symm.trans (hvan 5)
  have h6 := (hp_poly (tenPointTriangularStencil 6)).symm.trans (hvan 6)
  have h7 := (hp_poly (tenPointTriangularStencil 7)).symm.trans (hvan 7)
  have h8 := (hp_poly (tenPointTriangularStencil 8)).symm.trans (hvan 8)
  have h9 := (hp_poly (tenPointTriangularStencil 9)).symm.trans (hvan 9)
  simp only [tenPointTriangularStencil_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ha0 : a (tenLatticeIndex 0) = 0 := by linarith
  have ha1 : a (tenLatticeIndex 1) = 0 := by linarith
  have ha2 : a (tenLatticeIndex 2) = 0 := by linarith
  have ha3 : a (tenLatticeIndex 3) = 0 := by linarith
  have ha6 : a (tenLatticeIndex 6) = 0 := by linarith
  have ha5 : a (tenLatticeIndex 5) = 0 := by linarith
  have ha8 : a (tenLatticeIndex 8) = 0 := by linarith
  have ha4 : a (tenLatticeIndex 4) = 0 := by linarith
  have ha7 : a (tenLatticeIndex 7) = 0 := by linarith
  have ha9 : a (tenLatticeIndex 9) = 0 := by linarith
  ext z
  rw [hp_poly z, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]
  simp

/-- 15-node scattered discretization inside `poissonDisk`: 10 interior-core nodes forming a scaled
triangular stencil around `(0.45, 0.45)`, 1 near-boundary interior node `(0.95, 0.5)`, and 4
boundary nodes on `frontier poissonDisk`. -/
noncomputable def diskBenchmarkNodes : Fin 15 → EuclideanSpace ℝ (Fin 2) := fun k ↦
  if hk : k.1 < 10 then
    !₂[(7 / 20 : ℝ), (7 / 20 : ℝ)] + (1 / 10 : ℝ) • tenPointTriangularStencil ⟨k.1, hk⟩
  else if k.1 = 10 then !₂[(19 / 20 : ℝ), (1 / 2 : ℝ)]
  else if k.1 = 11 then !₂[1, (1 / 2 : ℝ)]
  else if k.1 = 12 then !₂[0, (1 / 2 : ℝ)]
  else if k.1 = 13 then !₂[(1 / 2 : ℝ), 1]
  else !₂[(1 / 2 : ℝ), 0]

/-- Definitional formula for `diskBenchmarkNodes`. -/
theorem diskBenchmarkNodes_def (k : Fin 15) :
    diskBenchmarkNodes k =
      if hk : k.1 < 10 then
        !₂[(7 / 20 : ℝ), (7 / 20 : ℝ)] + (1 / 10 : ℝ) • tenPointTriangularStencil ⟨k.1, hk⟩
      else if k.1 = 10 then !₂[(19 / 20 : ℝ), (1 / 2 : ℝ)]
      else if k.1 = 11 then !₂[1, (1 / 2 : ℝ)]
      else if k.1 = 12 then !₂[0, (1 / 2 : ℝ)]
      else if k.1 = 13 then !₂[(1 / 2 : ℝ), 1]
      else !₂[(1 / 2 : ℝ), 0] := rfl

private lemma diskBenchmarkNodes_mem_interiorCoreRegion_of_lt_ten {k : Fin 15} (hk : k.1 < 10) :
    diskBenchmarkNodes k ∈ interiorCoreRegion := by
  rw [mem_interiorCoreRegion_iff]
  have hsq : ‖diskBenchmarkNodes k - poissonCenter‖ ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
    rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, poissonCenter_apply_zero,
      poissonCenter_apply_one, diskBenchmarkNodes_def, dite_eq_left hk]
    generalize (⟨k.1, hk⟩ : Fin 10) = m
    change ((7 / 20 + (1 / 10) * tenPointTriangularStencil m 0) - 1 / 2) ^ 2 +
        ((7 / 20 + (1 / 10) * tenPointTriangularStencil m 1) - 1 / 2) ^ 2 ≤ (2 / 5 : ℝ) ^ 2
    fin_cases m <;>
      simp only [tenPointTriangularStencil_def, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hle : ‖diskBenchmarkNodes k - poissonCenter‖ ≤ (2 / 5 : ℝ) := by
    nlinarith [norm_nonneg (diskBenchmarkNodes k - poissonCenter)]
  exact ⟨mem_poissonDisk_iff.mpr (hle.trans (by norm_num)), hle⟩

private lemma diskBenchmarkNodes_mem_nearBoundaryRegion_of_ten_le {k : Fin 15} (hk : 10 ≤ k.1) :
    diskBenchmarkNodes k ∈ nearBoundaryRegion := by
  rw [mem_nearBoundaryRegion_iff]
  have hnot : ¬ k.1 < 10 := by omega
  have hsq_lt : (2 / 5 : ℝ) ^ 2 < ‖diskBenchmarkNodes k - poissonCenter‖ ^ 2 := by
    rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, poissonCenter_apply_zero,
      poissonCenter_apply_one, diskBenchmarkNodes_def, dite_eq_right hnot]
    have hval := k.2
    interval_cases k.1 <;> norm_num
  have hsq_le : ‖diskBenchmarkNodes k - poissonCenter‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, poissonCenter_apply_zero,
      poissonCenter_apply_one, diskBenchmarkNodes_def, dite_eq_right hnot]
    have hval := k.2
    interval_cases k.1 <;> norm_num
  refine ⟨mem_poissonDisk_iff.mpr ?_, ?_⟩
  · nlinarith [norm_nonneg (diskBenchmarkNodes k - poissonCenter)]
  · nlinarith [norm_nonneg (diskBenchmarkNodes k - poissonCenter)]

/-- All 15 nodes of `diskBenchmarkNodes` are pairwise distinct. -/
theorem injective_diskBenchmarkNodes : Function.Injective diskBenchmarkNodes := by
  intro a b hab
  by_cases ha : a.1 < 10 <;> by_cases hb : b.1 < 10
  · have hfa := diskBenchmarkNodes_def a
    have hfb := diskBenchmarkNodes_def b
    rw [dite_eq_left ha] at hfa
    rw [dite_eq_left hb] at hfb
    have hsum : (1 / 10 : ℝ) • tenPointTriangularStencil ⟨a.1, ha⟩ =
        (1 / 10 : ℝ) • tenPointTriangularStencil ⟨b.1, hb⟩ :=
      add_left_cancel (hfa.symm.trans (hab.trans hfb))
    have hten := smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 10 : ℝ) ≠ 0)
      hsum
    have heq : (⟨a.1, ha⟩ : Fin 10) = ⟨b.1, hb⟩ := injective_tenPointTriangularStencil hten
    exact Fin.ext (congrArg (Fin.val (n := 10)) heq)
  · have hcore := diskBenchmarkNodes_mem_interiorCoreRegion_of_lt_ten ha
    have hbnd := diskBenchmarkNodes_mem_nearBoundaryRegion_of_ten_le (by omega : 10 ≤ b.1)
    rw [hab] at hcore
    exact absurd hbnd (Set.disjoint_right.mp disjoint_nearBoundaryRegion_interiorCoreRegion hcore)
  · have hbnd := diskBenchmarkNodes_mem_nearBoundaryRegion_of_ten_le (by omega : 10 ≤ a.1)
    have hcore := diskBenchmarkNodes_mem_interiorCoreRegion_of_lt_ten hb
    rw [hab] at hbnd
    exact absurd hbnd (Set.disjoint_right.mp disjoint_nearBoundaryRegion_interiorCoreRegion hcore)
  · have hpair : diskBenchmarkNodes a 0 = diskBenchmarkNodes b 0 ∧
        diskBenchmarkNodes a 1 = diskBenchmarkNodes b 1 :=
      ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab,
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab⟩
    have ha_ge : 10 ≤ a.1 := by omega
    have hb_ge : 10 ≤ b.1 := by omega
    have ha_lt := a.2
    have hb_lt := b.2
    rw [diskBenchmarkNodes_def, dite_eq_right ha] at hpair
    rw [diskBenchmarkNodes_def, dite_eq_right hb] at hpair
    interval_cases ha_val : a.1 <;> interval_cases hb_val : b.1 <;>
      first
      | exact Fin.ext (ha_val.trans hb_val.symm)
      | (exfalso
         norm_num at hpair)

/-- Every node of `diskBenchmarkNodes` lies in the closed disk `poissonDisk`. -/
theorem diskBenchmarkNodes_mem_poissonDisk (k : Fin 15) : diskBenchmarkNodes k ∈ poissonDisk := by
  by_cases hk : k.1 < 10
  · exact (mem_interiorCoreRegion_iff.mp (diskBenchmarkNodes_mem_interiorCoreRegion_of_lt_ten hk)).1
  · exact (mem_nearBoundaryRegion_iff.mp
      (diskBenchmarkNodes_mem_nearBoundaryRegion_of_ten_le (by omega))).1

/-- Node `5` (`(0.45, 0.45)`) lies in `interiorCoreRegion`. -/
theorem diskBenchmarkNodes_five_mem_interiorCoreRegion :
    diskBenchmarkNodes 5 ∈ interiorCoreRegion :=
  diskBenchmarkNodes_mem_interiorCoreRegion_of_lt_ten (by decide)

/-- Node `10` (`(0.95, 0.5)`) lies in both `nearBoundaryRegion` and `interior poissonDisk`. -/
theorem diskBenchmarkNodes_ten_mem_nearBoundaryRegion_and_interior :
    diskBenchmarkNodes 10 ∈ nearBoundaryRegion ∧ diskBenchmarkNodes 10 ∈ interior poissonDisk := by
  refine ⟨diskBenchmarkNodes_mem_nearBoundaryRegion_of_ten_le (by decide), ?_⟩
  rw [interior_poissonDisk, Metric.mem_ball, dist_eq_norm]
  have hsq : ‖diskBenchmarkNodes 10 - poissonCenter‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, poissonCenter_apply_zero,
      poissonCenter_apply_one, diskBenchmarkNodes_def]
    norm_num
  nlinarith [norm_nonneg (diskBenchmarkNodes 10 - poissonCenter)]

private lemma diskBenchmarkNodes_mem_frontier_of_eleven_le {k : Fin 15} (hk : 11 ≤ k.1) :
    diskBenchmarkNodes k ∈ frontier poissonDisk := by
  rw [frontier_poissonDisk, Metric.mem_sphere, dist_eq_norm]
  have hnot : ¬ k.1 < 10 := by omega
  have hsq : ‖diskBenchmarkNodes k - poissonCenter‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, poissonCenter_apply_zero,
      poissonCenter_apply_one, diskBenchmarkNodes_def, dite_eq_right hnot]
    have hlt := k.2
    interval_cases k.1 <;> norm_num
  nlinarith [norm_nonneg (diskBenchmarkNodes k - poissonCenter)]

/-- Node `11` (`(1, 0.5)`) lies on `frontier poissonDisk`. -/
theorem diskBenchmarkNodes_eleven_mem_frontier :
    diskBenchmarkNodes 11 ∈ frontier poissonDisk :=
  diskBenchmarkNodes_mem_frontier_of_eleven_le (by decide)

/-- Exact characterization of the interior nodes of `diskBenchmarkNodes`: indices `0..10`. -/
theorem interiorNodes_diskBenchmarkNodes :
    interiorNodes diskBenchmarkNodes = Finset.univ.filter fun k : Fin 15 ↦ k.1 < 11 := by
  ext k
  simp only [mem_interiorNodes_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hk_int
    by_contra hnot
    have hge : 11 ≤ k.1 := by omega
    have hfr := diskBenchmarkNodes_mem_frontier_of_eleven_le hge
    exact Set.disjoint_left.mp disjoint_interior_frontier_poissonDisk hk_int hfr
  · intro hk_lt
    by_cases hk10 : k.1 < 10
    · exact interiorCoreRegion_subset_interior_poissonDisk
        (diskBenchmarkNodes_mem_interiorCoreRegion_of_lt_ten hk10)
    · have hk_eq : k = 10 := Fin.ext (by omega)
      rw [hk_eq]
      exact diskBenchmarkNodes_ten_mem_nearBoundaryRegion_and_interior.2

/-- Exact interior node count $N_{\mathrm{int}} = 11$ for `diskBenchmarkNodes`. -/
theorem numInteriorNodes_diskBenchmarkNodes : numInteriorNodes diskBenchmarkNodes = 11 := by
  rw [numInteriorNodes_def, interiorNodes_diskBenchmarkNodes]
  decide

/-- `diskBenchmarkNodes` has nonempty interior node set. -/
theorem nonempty_interiorNodes_diskBenchmarkNodes :
    (interiorNodes diskBenchmarkNodes).Nonempty :=
  (numInteriorNodes_pos_iff diskBenchmarkNodes).mp
    (by rw [numInteriorNodes_diskBenchmarkNodes]; decide)

/-- The 10-point interior-core stencil around node `5` in `diskBenchmarkNodes`. -/
def benchmarkCenterStencil : Finset (Fin 15) :=
  Finset.univ.filter fun k : Fin 15 ↦ k.1 < 10

/-- Definitional formula for `benchmarkCenterStencil`. -/
theorem benchmarkCenterStencil_def :
    benchmarkCenterStencil = Finset.univ.filter fun k : Fin 15 ↦ k.1 < 10 := rfl

/-- `benchmarkCenterStencil` has cardinality `10`. -/
theorem card_benchmarkCenterStencil : benchmarkCenterStencil.card = 10 := by
  rw [benchmarkCenterStencil_def]
  decide

private lemma norm_sq_benchmark_sub_five_le {j : Fin 15} (hj : j ∈ benchmarkCenterStencil) :
    ‖diskBenchmarkNodes j - diskBenchmarkNodes 5‖ ^ 2 ≤ (5 / 100 : ℝ) := by
  have hj10 : j.1 < 10 := (Finset.mem_filter.mp hj).2
  rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, diskBenchmarkNodes_def, dite_eq_left hj10,
    diskBenchmarkNodes_def, dite_eq_left (by decide : (5 : Fin 15).1 < 10)]
  generalize (⟨j.1, hj10⟩ : Fin 10) = m
  change ((7 / 20 + (1 / 10) * tenPointTriangularStencil m 0) -
      (7 / 20 + (1 / 10) * tenPointTriangularStencil 5 0)) ^ 2 +
      ((7 / 20 + (1 / 10) * tenPointTriangularStencil m 1) -
      (7 / 20 + (1 / 10) * tenPointTriangularStencil 5 1)) ^ 2 ≤ (5 / 100 : ℝ)
  fin_cases m <;>
    simp only [tenPointTriangularStencil_def, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma norm_sq_benchmark_sub_five_ge {k : Fin 15} (hk : k ∉ benchmarkCenterStencil) :
    (205 / 1000 : ℝ) ≤ ‖diskBenchmarkNodes k - diskBenchmarkNodes 5‖ ^ 2 := by
  have hk_not : ¬ k.1 < 10 := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  rw [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply, diskBenchmarkNodes_def, dite_eq_right hk_not,
    diskBenchmarkNodes_def, dite_eq_left (by decide : (5 : Fin 15).1 < 10)]
  have hlt := k.2
  have hge : 10 ≤ k.1 := by omega
  interval_cases k.1 <;>
    simp only [tenPointTriangularStencil_def] <;>
    norm_num

/-- `benchmarkCenterStencil` is a `10`-nearest-neighbour stencil of node `5` in
`diskBenchmarkNodes`. -/
theorem isNearestNeighbourStencil_benchmarkCenterStencil :
    IsNearestNeighbourStencil diskBenchmarkNodes 5 10 benchmarkCenterStencil := by
  rw [isNearestNeighbourStencil_iff]
  refine ⟨card_benchmarkCenterStencil, fun j hj k hk ↦ ?_⟩
  have h1 := norm_sq_benchmark_sub_five_le hj
  have h2 := norm_sq_benchmark_sub_five_ge hk
  have hlt : ‖diskBenchmarkNodes j - diskBenchmarkNodes 5‖ ^ 2 ≤
      ‖diskBenchmarkNodes k - diskBenchmarkNodes 5‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (diskBenchmarkNodes j - diskBenchmarkNodes 5),
    norm_nonneg (diskBenchmarkNodes k - diskBenchmarkNodes 5)]

/-- Uniqueness of the `10`-nearest-neighbour stencil of node `5` in `diskBenchmarkNodes`, via
strict radial separation between the 10 core nodes and the outer 5 nodes. -/
theorem eq_benchmarkCenterStencil_of_isNearestNeighbourStencil {S : Finset (Fin 15)}
    (hS : IsNearestNeighbourStencil diskBenchmarkNodes 5 10 S) :
    S = benchmarkCenterStencil := by
  refine eq_of_isNearestNeighbourStencil_of_strict_gap
    isNearestNeighbourStencil_benchmarkCenterStencil hS fun j hj k hk ↦ ?_
  have h1 := norm_sq_benchmark_sub_five_le hj
  have h2 := norm_sq_benchmark_sub_five_ge hk
  have hlt : ‖diskBenchmarkNodes j - diskBenchmarkNodes 5‖ ^ 2 <
      ‖diskBenchmarkNodes k - diskBenchmarkNodes 5‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (diskBenchmarkNodes j - diskBenchmarkNodes 5),
    norm_nonneg (diskBenchmarkNodes k - diskBenchmarkNodes 5)]

/-- **Cubic polynomial unisolvency on `benchmarkCenterStencil`**: the 10-point interior stencil of
`diskBenchmarkNodes` is unisolvent for bivariate polynomials of degree at most `3`. -/
theorem isPolyUnisolventOn_benchmarkCenterStencil :
    RadialBasis.IsPolyUnisolventOn 2 3
      (fun j : benchmarkCenterStencil ↦ diskBenchmarkNodes j.1) := by
  let e : benchmarkCenterStencil ≃ Fin 10 :=
    { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun m ↦ ⟨⟨m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun m ↦ Fin.ext rfl }
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ (1 / 10 : ℝ) • v
      map_add' := fun u v ↦ smul_add (1 / 10 : ℝ) u v
      map_smul' := fun c v ↦ by rw [RingHom.id_apply, smul_comm]
      invFun := fun v ↦ (10 : ℝ) • v
      left_inv := fun v ↦ by simp [smul_smul]
      right_inv := fun v ↦ by simp [smul_smul] }
  let b : EuclideanSpace ℝ (Fin 2) := !₂[(7 / 20 : ℝ), (7 / 20 : ℝ)]
  have hfun : (fun j : benchmarkCenterStencil ↦ diskBenchmarkNodes j.1) =
      fun j ↦ A ((tenPointTriangularStencil ∘ e) j) + b := by
    ext j k
    have hj : j.1.1 < 10 := (Finset.mem_filter.mp j.2).2
    rw [diskBenchmarkNodes_def, dite_eq_left hj]
    simp only [A, b, Function.comp_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_comm]
    rfl
  rw [hfun, RadialBasis.isPolyUnisolventOn_comp_linearEquiv_add A b,
    RadialBasis.isPolyUnisolventOn_congr_equiv e]
  exact isPolyUnisolventOn_tenPointTriangularStencil

/-- **Active saddle-point invertibility witness on `diskBenchmarkNodes`**: the cubic PHS
saddle-point matrix on `benchmarkCenterStencil` is invertible. -/
theorem isUnit_cubicPhsSaddleMatrix_benchmarkCenterStencil :
    IsUnit (RadialBasis.phsSaddleMatrix 2 3 3
      (fun j : benchmarkCenterStencil ↦ diskBenchmarkNodes j.1)) := by
  have hinj : Function.Injective (fun j : benchmarkCenterStencil ↦ diskBenchmarkNodes j.1) :=
    injective_diskBenchmarkNodes.comp Subtype.coe_injective
  exact (isUnit_cubicPhsSaddleMatrix_iff hinj).mpr isPolyUnisolventOn_benchmarkCenterStencil

/-- Benchmark check: a strictly positive interior error field yields $\delta N^\pm = 1$ on
`diskBenchmarkNodes`. -/
theorem signedCountIndicator_diskBenchmarkNodes_one :
    signedCountIndicator diskBenchmarkNodes (fun _ ↦ (1 : ℝ)) = 1 :=
  (signedCountIndicator_eq_one_iff nonempty_interiorNodes_diskBenchmarkNodes _).mpr
    fun _ _ ↦ by norm_num

/-- Benchmark check: a strictly negative interior error field yields $\delta N^\pm = -1$ on
`diskBenchmarkNodes`. -/
theorem signedCountIndicator_diskBenchmarkNodes_neg_one :
    signedCountIndicator diskBenchmarkNodes (fun _ ↦ (-1 : ℝ)) = -1 :=
  (signedCountIndicator_eq_neg_one_iff nonempty_interiorNodes_diskBenchmarkNodes _).mpr
    fun _ _ ↦ by norm_num

/-- Mixed-sign nodal test field on `diskBenchmarkNodes` taking `+1` at node `0`, `-1` at node `1`,
and `0` elsewhere. -/
def benchmarkMixedError (k : Fin 15) : ℝ :=
  if k = 0 then 1 else if k = 1 then -1 else 0

/-- Definitional formula for `benchmarkMixedError`. -/
theorem benchmarkMixedError_def (k : Fin 15) :
    benchmarkMixedError k = if k = 0 then 1 else if k = 1 then -1 else 0 := rfl

/-- Benchmark check: `benchmarkMixedError` gives a root $\delta N^\pm = 0$ on
`diskBenchmarkNodes`. -/
theorem signedCountIndicator_diskBenchmarkNodes_benchmarkMixedError :
    signedCountIndicator diskBenchmarkNodes benchmarkMixedError = 0 := by
  have hpos : posErrorInteriorNodes diskBenchmarkNodes benchmarkMixedError = {0} := by
    ext k
    simp only [mem_posErrorInteriorNodes_iff, Finset.mem_singleton,
      interiorNodes_diskBenchmarkNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      benchmarkMixedError_def]
    fin_cases k <;> norm_num
  have hneg : negErrorInteriorNodes diskBenchmarkNodes benchmarkMixedError = {1} := by
    ext k
    simp only [mem_negErrorInteriorNodes_iff, Finset.mem_singleton,
      interiorNodes_diskBenchmarkNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      benchmarkMixedError_def]
    fin_cases k <;> norm_num
  rw [signedCountIndicator_eq_zero_iff nonempty_interiorNodes_diskBenchmarkNodes, hpos, hneg,
    Finset.card_singleton, Finset.card_singleton]

/-- Benchmark check: at the root `benchmarkMixedError` on `diskBenchmarkNodes`, the maximum
interior error remains strictly positive (`0 < maxInteriorError`). -/
theorem maxInteriorError_diskBenchmarkNodes_benchmarkMixedError_pos :
    0 < maxInteriorError diskBenchmarkNodes benchmarkMixedError := by
  have h0_mem : (0 : Fin 15) ∈ interiorNodes diskBenchmarkNodes := by
    rw [interiorNodes_diskBenchmarkNodes, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by decide⟩
  have hle : |benchmarkMixedError 0| ≤ maxInteriorError diskBenchmarkNodes benchmarkMixedError :=
    abs_le_maxInteriorError h0_mem
  have hval : |benchmarkMixedError 0| = 1 := by simp [benchmarkMixedError_def]
  linarith

end BenchmarkWitness

end Papers.arxiv_2303_02252
