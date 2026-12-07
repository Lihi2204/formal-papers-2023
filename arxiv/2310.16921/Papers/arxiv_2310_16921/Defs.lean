module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Zhu, Joseph M. Lukens, Brian T.
   Kirby, "On the connection between least squares, regularization, and classical shadows",
   arXiv:2310.16921 (v4), https://arxiv.org/abs/2310.16921, DOI:
   https://doi.org/10.22331/q-2024-08-29-1455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# POVM Measurements, Linear Measurement Maps, and Rank-1 Orthonormal POVMs

Core definitions and algebraic properties for Section 2 (`sec:background`) of
Zhihui Zhu, Joseph M. Lukens, and Brian T. Kirby, *On the connection between least squares,
regularization, and classical shadows* (`arXiv:2310.16921v4`, *Quantum* 8, 1455 (2024)).

## Main declarations

- `bornProb`, `bornStdSimplex`: Born-rule outcome probabilities `Re (trace (A k * ρ))` and induced
  simplex distribution on outcomes.
- `empiricalFreq`: empirical relative frequencies `f k / L` from `L` repeated shots.
- `realVecToC`, `realEnsembleVecToC`: canonical embedding of real frequency vectors into
  complex Euclidean spaces.
- `matVecEquiv`, `povmOpMatrix`: matrix vectorization and matrix representation of a POVM.
- `povmOpVec`, `povmOp`, `povmAdjoint`: single-POVM measurement linear operator
  `X ↦ (trace (A k * X))_k` and its adjoint `y ↦ ∑ k, y k • A k`.
- `ensembleOpVec`, `ensembleOp`, `ensembleAdjoint`, `ensembleGramOpVec`, `ensembleGramOp`,
  `IsInformationallyComplete`: stacked `M`-POVM measurement operator, normal operator `A† ∘ A`,
  and tomographic completeness characterizations.
- `rankOnePOVMOfUnitary`, `isPOVM_rankOnePOVMOfUnitary`, `bornProb_rankOnePOVMOfUnitary`,
  `povmAdjoint_oneHot_rankOne`: rank-1 orthonormal POVMs from unitary matrices.

## Source correspondence

- `\label{The defi of POVM 2}`: `bornProb`, `bornStdSimplex`.
- `\label{eq:empirical-prob}`: `empiricalFreq`, `empiricalFreq_one_shot`.
- `\label{Probability of rank-1 orth POVM}`: `bornProb_rankOnePOVMOfUnitary`.
- `\label{eq:vector form}`: `matVecEquiv`, `povmOpMatrix`, `povmOp_eq_conjTranspose_mulVec`.
- `\label{eq:map-M-POVM}`: `ensembleOp`, `ensembleAdjoint_apply`, `ensembleGramOp`.
- `\label{eq:Aadjoint-rank-one}`: `povmAdjoint_oneHot_rankOne`.
-/

public section

noncomputable section

open Convexity
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2310_16921

section BornAndEmpirical

variable {d κ ι : Type*}

/-- Born-rule probability `Re(trace (A k * ρ))` of outcome `k` when measuring POVM element
`A k` on state `ρ`. When `A k` and `ρ` are Hermitian, the imaginary part of `trace (A k * ρ)`
vanishes. -/
def bornProb [Fintype d] (A : κ → Matrix d d ℂ) (ρ : Matrix d d ℂ) (k : κ) : ℝ :=
  ((A k * ρ).trace).re

/-- Definitional unfolding of `bornProb`. -/
theorem bornProb_def [Fintype d] (A : κ → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    bornProb A ρ = fun k ↦ ((A k * ρ).trace).re := by rfl

/-- Pointwise evaluation of `bornProb`. -/
@[simp, grind =]
theorem bornProb_apply [Fintype d] (A : κ → Matrix d d ℂ) (ρ : Matrix d d ℂ) (k : κ) :
    bornProb A ρ k = ((A k * ρ).trace).re := by rfl

/-- For Hermitian `A k` and Hermitian `ρ`, `(A k * ρ).trace` is real and equals
`(bornProb A ρ k : ℂ)`. -/
theorem bornProb_ofReal [Fintype d] {A : κ → Matrix d d ℂ} {ρ : Matrix d d ℂ} {k : κ}
    (hA : (A k).IsHermitian) (hρ : ρ.IsHermitian) :
    ((bornProb A ρ k : ℝ) : ℂ) = (A k * ρ).trace := by
  have hconj : star (A k * ρ).trace = (A k * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq,
      Matrix.trace_mul_comm]
  rw [bornProb_apply]
  exact Complex.conj_eq_iff_re.mp hconj

/-- For a POVM `A` and density matrix `ρ`, Born-rule probabilities are nonnegative. -/
theorem bornProb_nonneg [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hA : Matrix.IsPOVM A) (hρ : ρ.IsDensityMatrix) (k : κ) :
    0 ≤ bornProb A ρ k := by
  rw [bornProb_apply]
  have hre := (hA.1 k).re_frobenius_inner_nonneg hρ.posSemidef
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hA.1 k).isHermitian.eq] at hre
  exact hre

/-- For a POVM `A` and density matrix `ρ`, Born-rule probabilities sum to `1`. -/
theorem sum_bornProb_eq_one [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hA : Matrix.IsPOVM A) (hρ : ρ.IsDensityMatrix) :
    ∑ k : κ, bornProb A ρ k = 1 := by
  rw [← Complex.ofReal_inj]
  push_cast
  have hsum : ∑ k : κ, ((bornProb A ρ k : ℝ) : ℂ) = ∑ k : κ, (A k * ρ).trace := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact bornProb_ofReal (hA.1 k).isHermitian hρ.isHermitian
  rw [hsum, ← Matrix.trace_sum, ← Finset.sum_mul, hA.2, Matrix.one_mul, hρ.trace]

/-- For a POVM `A` and density matrix `ρ`, each Born-rule probability is at most `1`. -/
theorem bornProb_le_one [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hA : Matrix.IsPOVM A) (hρ : ρ.IsDensityMatrix) (k : κ) :
    bornProb A ρ k ≤ 1 := by
  rw [← sum_bornProb_eq_one hA hρ]
  exact Finset.single_le_sum (fun j _ ↦ bornProb_nonneg hA hρ j) (Finset.mem_univ k)

/-- The `StdSimplex NNReal κ` probability vector of Born-rule outcome probabilities for a POVM
`A` and density matrix `ρ`. -/
def bornStdSimplex [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hA : Matrix.IsPOVM A) (hρ : ρ.IsDensityMatrix) : StdSimplex NNReal κ := by
  classical
  let w : κ → ℝ≥0 := fun k ↦ ⟨bornProb A ρ k, bornProb_nonneg hA hρ k⟩
  exact ⟨Finsupp.equivFunOnFinite.symm w, fun k ↦ by positivity, by
    apply NNReal.coe_injective
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), NNReal.coe_sum, NNReal.coe_one]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (sum_bornProb_eq_one hA hρ)⟩

/-- Coordinate evaluation of `bornStdSimplex hA hρ`. -/
@[simp, grind =]
theorem bornStdSimplex_weights [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hA : Matrix.IsPOVM A) (hρ : ρ.IsDensityMatrix) (k : κ) :
    ((bornStdSimplex hA hρ).weights k : ℝ) = bornProb A ρ k := by
  classical
  rfl

/-- Empirical frequency `f k / L` of outcome `k` across `L` measurement shots. -/
def empiricalFreq (L : ℕ) (f : κ → ℕ) (k : κ) : ℝ :=
  (f k : ℝ) / (L : ℝ)

/-- Definitional unfolding of `empiricalFreq`. -/
theorem empiricalFreq_def (L : ℕ) (f : κ → ℕ) :
    empiricalFreq L f = fun k ↦ (f k : ℝ) / (L : ℝ) := by rfl

/-- Pointwise evaluation of `empiricalFreq`. -/
@[simp, grind =]
theorem empiricalFreq_apply (L : ℕ) (f : κ → ℕ) (k : κ) :
    empiricalFreq L f k = (f k : ℝ) / (L : ℝ) := by rfl

/-- Empirical frequencies are always nonnegative. -/
theorem empiricalFreq_nonneg (L : ℕ) (f : κ → ℕ) (k : κ) : 0 ≤ empiricalFreq L f k := by
  rw [empiricalFreq_apply]
  positivity

/-- When `0 < L` and the outcome counts `f` sum to `L`, empirical frequencies sum to `1`. -/
theorem sum_empiricalFreq_eq_one [Fintype κ] {L : ℕ} (hL : 0 < L) {f : κ → ℕ}
    (hf : ∑ k : κ, f k = L) : ∑ k : κ, empiricalFreq L f k = 1 := by
  simp only [empiricalFreq_apply, ← Finset.sum_div]
  have hcast : (∑ k : κ, (f k : ℝ)) = (L : ℝ) := by exact_mod_cast hf
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hL.ne')]

/-- In the single-shot regime (`L = 1`, `∑ k, f k = 1`), the empirical frequency vector is a
one-hot basis vector `Pi.single k₀ 1`. -/
theorem empiricalFreq_one_shot [Fintype κ] [DecidableEq κ] {f : κ → ℕ}
    (hf : ∑ k : κ, f k = 1) :
    ∃ k₀ : κ, empiricalFreq 1 f = Pi.single k₀ 1 := by
  have hex : ∃ k₀ : κ, f k₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    simp [hnone] at hf
  obtain ⟨k₀, hk₀⟩ := hex
  have hle : f k₀ ≤ ∑ k : κ, f k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
  have hfk₀ : f k₀ = 1 := by omega
  have hzero : ∀ k : κ, k ≠ k₀ → f k = 0 := fun k hk ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)
    rw [hf, hfk₀] at hsplit
    have hsum0 : ∑ j ∈ Finset.univ.erase k₀, f j = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hsum0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  refine ⟨k₀, funext fun k ↦ ?_⟩
  by_cases hk : k = k₀
  · subst hk; simp [empiricalFreq_apply, hfk₀]
  · simp [empiricalFreq_apply, hzero k hk, hk]

/-- Canonical lift of a real vector `v : α → ℝ` into `EuclideanSpace ℂ α`. -/
def realVecToC {α : Type*} (v : α → ℝ) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun i ↦ (v i : ℂ))

/-- Definitional unfolding of `realVecToC`. -/
theorem realVecToC_def {α : Type*} (v : α → ℝ) :
    realVecToC v = WithLp.toLp 2 (fun i ↦ (v i : ℂ)) := by rfl

/-- Coordinate evaluation of `realVecToC`. -/
@[simp, grind =]
theorem realVecToC_apply {α : Type*} (v : α → ℝ) (i : α) :
    realVecToC v i = (v i : ℂ) := by rfl

/-- `realVecToC` is injective. -/
theorem realVecToC_injective {α : Type*} : Function.Injective (realVecToC (α := α)) := by
  intro u v huv
  funext i
  exact Complex.ofReal_injective (congrArg (fun x : EuclideanSpace ℂ α ↦ x i) huv)

/-- `realVecToC` preserves addition. -/
@[simp]
theorem realVecToC_add {α : Type*} (u v : α → ℝ) :
    realVecToC (u + v) = realVecToC u + realVecToC v := by
  ext i; simp

/-- `realVecToC` preserves real scalar multiplication. -/
@[simp]
theorem realVecToC_smul {α : Type*} (c : ℝ) (v : α → ℝ) :
    realVecToC (c • v) = (c : ℂ) • realVecToC v := by
  ext i; simp

/-- Canonical lift of an ensemble of real vectors `p : ι → κ → ℝ` into
`EuclideanSpace ℂ (ι × κ)`. -/
def realEnsembleVecToC (p : ι → κ → ℝ) : EuclideanSpace ℂ (ι × κ) :=
  realVecToC (Function.uncurry p)

/-- Definitional unfolding of `realEnsembleVecToC`. -/
theorem realEnsembleVecToC_def (p : ι → κ → ℝ) :
    realEnsembleVecToC p = realVecToC (Function.uncurry p) := by rfl

/-- Coordinate evaluation of `realEnsembleVecToC`. -/
@[simp, grind =]
theorem realEnsembleVecToC_apply (p : ι → κ → ℝ) (mk : ι × κ) :
    realEnsembleVecToC p mk = (p mk.1 mk.2 : ℂ) := by rfl

end BornAndEmpirical

section LinearMeasurementMaps

variable {d κ ι : Type*}

/-- Matrix vectorization `Matrix d d ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (d × d)` flattening entries
`(i, j) ↦ M i j`. -/
def matVecEquiv (d : Type*) : Matrix d d ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (d × d) where
  toFun M := WithLp.toLp 2 (fun ij ↦ M ij.1 ij.2)
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ij; rfl
  map_add' _ _ := by ext ij; rfl
  map_smul' _ _ := by ext ij; rfl

/-- Entrywise evaluation of `matVecEquiv d M`. -/
@[simp, grind =]
theorem matVecEquiv_apply (M : Matrix d d ℂ) (ij : d × d) :
    matVecEquiv d M ij = M ij.1 ij.2 := by rfl

/-- Entrywise evaluation of `(matVecEquiv d).symm v`. -/
@[simp, grind =]
theorem matVecEquiv_symm_apply (v : EuclideanSpace ℂ (d × d)) (i j : d) :
    (matVecEquiv d).symm v i j = v (i, j) := by rfl

/-- `matVecEquiv` preserves the inner product:
`⟪matVecEquiv d A, matVecEquiv d B⟫_ℂ = ⟪A, B⟫_ℂ = (Aᴴ * B).trace`. -/
theorem inner_matVecEquiv [Fintype d] (A B : Matrix d d ℂ) :
    ⟪matVecEquiv d A, matVecEquiv d B⟫_ℂ = ⟪A, B⟫_ℂ := by
  rw [PiLp.inner_apply, Matrix.frobenius_inner_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matVecEquiv_apply]

/-- `matVecEquiv` preserves the Frobenius norm: `‖matVecEquiv d M‖ = ‖M‖`. -/
theorem norm_matVecEquiv [Fintype d] (M : Matrix d d ℂ) :
    ‖matVecEquiv d M‖ = ‖M‖ := by
  have hsq : ‖matVecEquiv d M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_matVecEquiv]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `matVecEquiv` preserves distances. -/
theorem norm_matVecEquiv_sub [Fintype d] (A B : Matrix d d ℂ) :
    ‖matVecEquiv d A - matVecEquiv d B‖ = ‖A - B‖ := by
  rw [← map_sub, norm_matVecEquiv]

/-- The matrix `B : Matrix (d × d) κ ℂ` whose `k`-th column is `vec (A k)`. -/
def povmOpMatrix (A : κ → Matrix d d ℂ) : Matrix (d × d) κ ℂ :=
  Matrix.of fun ij k ↦ A k ij.1 ij.2

/-- Entrywise evaluation of `povmOpMatrix A`. -/
@[simp, grind =]
theorem povmOpMatrix_apply (A : κ → Matrix d d ℂ) (ij : d × d) (k : κ) :
    povmOpMatrix A ij k = A k ij.1 ij.2 := by rfl

/-- Vectorized single-POVM measurement map
`EuclideanSpace ℂ (d × d) →ₗ[ℂ] EuclideanSpace ℂ κ`. -/
def povmOpVec [Fintype d] (A : κ → Matrix d d ℂ) :
    EuclideanSpace ℂ (d × d) →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun v := WithLp.toLp 2 (fun k ↦ (A k * (matVecEquiv d).symm v).trace)
  map_add' u v := by
    ext k
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c v := by
    ext k
    simp [Matrix.mul_smul, Matrix.trace_smul]

/-- Coordinate evaluation of `povmOpVec A`. -/
@[simp, grind =]
theorem povmOpVec_apply [Fintype d] (A : κ → Matrix d d ℂ)
    (v : EuclideanSpace ℂ (d × d)) (k : κ) :
    povmOpVec A v k = (A k * (matVecEquiv d).symm v).trace := by rfl

/-- Single-POVM linear measurement map `X ↦ (trace (A k * X))_{k : κ}` from
`Matrix d d ℂ` to `EuclideanSpace ℂ κ`. -/
def povmOp [Fintype d] (A : κ → Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] EuclideanSpace ℂ κ :=
  (povmOpVec A).comp (matVecEquiv d).toLinearMap

/-- Definitional unfolding of `povmOp`. -/
theorem povmOp_def [Fintype d] (A : κ → Matrix d d ℂ) :
    povmOp A = (povmOpVec A).comp (matVecEquiv d).toLinearMap := by rfl

/-- Coordinate evaluation of `povmOp A`. -/
@[simp, grind =]
theorem povmOp_apply [Fintype d] (A : κ → Matrix d d ℂ) (X : Matrix d d ℂ) (k : κ) :
    povmOp A X k = (A k * X).trace := by
  change (A k * (matVecEquiv d).symm (matVecEquiv d X)).trace = (A k * X).trace
  rw [(matVecEquiv d).symm_apply_apply]

/-- On Hermitian `ρ` and Hermitian POVM elements, `povmOp A ρ k` equals `(bornProb A ρ k : ℂ)`. -/
theorem povmOp_apply_of_isHermitian [Fintype d] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (k : κ) :
    povmOp A ρ k = (bornProb A ρ k : ℂ) := by
  rw [povmOp_apply, bornProb_ofReal (hA k) hρ]

/-- When every `A k` is Hermitian, `povmOp A X k` equals the Frobenius inner product
`⟪A k, X⟫_ℂ`. -/
theorem povmOp_apply_eq_inner [Fintype d] {A : κ → Matrix d d ℂ} (hA : ∀ k, (A k).IsHermitian)
    (X : Matrix d d ℂ) (k : κ) :
    povmOp A X k = ⟪A k, X⟫_ℂ := by
  rw [povmOp_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hA k).eq]

/-- Adjoint of `povmOp A` on `Matrix d d ℂ`, defined via `(povmOpVec A).adjoint`. -/
def povmAdjoint [Fintype d] [Fintype κ] (A : κ → Matrix d d ℂ) :
    EuclideanSpace ℂ κ →ₗ[ℂ] Matrix d d ℂ :=
  (matVecEquiv d).symm.toLinearMap.comp (povmOpVec A).adjoint

/-- Adjoint identity `⟪povmAdjoint A y, X⟫_ℂ = ⟪y, povmOp A X⟫_ℂ`. -/
theorem inner_povmAdjoint_left [Fintype d] [Fintype κ] (A : κ → Matrix d d ℂ)
    (y : EuclideanSpace ℂ κ) (X : Matrix d d ℂ) :
    ⟪povmAdjoint A y, X⟫_ℂ = ⟪y, povmOp A X⟫_ℂ := by
  rw [povmAdjoint]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← inner_matVecEquiv, (matVecEquiv d).apply_symm_apply, LinearMap.adjoint_inner_left]
  rfl

/-- Adjoint formula for a single POVM measurement map:
`povmAdjoint A y = ∑ k, y k • A k` whenever each `A k` is Hermitian. -/
theorem povmAdjoint_apply [Fintype d] [Fintype κ] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) (y : EuclideanSpace ℂ κ) :
    povmAdjoint A y = ∑ k : κ, y k • A k := by
  refine ext_inner_right ℂ fun X ↦ ?_
  rw [inner_povmAdjoint_left, PiLp.inner_apply]
  simp only [sum_inner, Matrix.frobenius_inner_smul_left, RCLike.inner_apply',
    povmOp_apply_eq_inner hA X, mul_comm]

/-- Adjoint of `povmOp A` applied to a real vector `realVecToC p` is
`∑ k, (p k : ℂ) • A k`. -/
theorem povmAdjoint_realVecToC [Fintype d] [Fintype κ] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) (p : κ → ℝ) :
    povmAdjoint A (realVecToC p) = ∑ k : κ, (p k : ℂ) • A k := by
  simp [povmAdjoint_apply hA]

/-- Vectorized matrix-product form of a single POVM operator (Eq. 5):
`povmOp A X = Bᴴ *ᵥ vec(X)` when each `A k` is Hermitian. -/
theorem povmOp_eq_conjTranspose_mulVec [Fintype d] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) (X : Matrix d d ℂ) :
    (povmOp A X).ofLp = (povmOpMatrix A)ᴴ *ᵥ (matVecEquiv d X).ofLp := by
  ext k
  rw [povmOp_apply, ← (hA k).eq, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Matrix.conjTranspose_apply, povmOpMatrix_apply, matVecEquiv_apply]

/-- Vectorized stacked linear measurement map
`EuclideanSpace ℂ (d × d) →ₗ[ℂ] EuclideanSpace ℂ (ι × κ)` (`Eq. 6`). -/
def ensembleOpVec [Fintype d] (A : ι → κ → Matrix d d ℂ) :
    EuclideanSpace ℂ (d × d) →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) where
  toFun v := WithLp.toLp 2 (fun mk ↦ (A mk.1 mk.2 * (matVecEquiv d).symm v).trace)
  map_add' u v := by
    ext mk
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c v := by
    ext mk
    simp [Matrix.mul_smul, Matrix.trace_smul]

/-- Coordinate evaluation of `ensembleOpVec A`. -/
@[simp, grind =]
theorem ensembleOpVec_apply [Fintype d] (A : ι → κ → Matrix d d ℂ)
    (v : EuclideanSpace ℂ (d × d)) (mk : ι × κ) :
    ensembleOpVec A v mk = (A mk.1 mk.2 * (matVecEquiv d).symm v).trace := by rfl

/-- Stacked linear measurement map `A : Matrix d d ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × κ)`
for an ensemble of `M` POVMs `{A m k}` (`Eq. 6`). -/
def ensembleOp [Fintype d] (A : ι → κ → Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  (ensembleOpVec A).comp (matVecEquiv d).toLinearMap

/-- Definitional unfolding of `ensembleOp`. -/
theorem ensembleOp_def [Fintype d] (A : ι → κ → Matrix d d ℂ) :
    ensembleOp A = (ensembleOpVec A).comp (matVecEquiv d).toLinearMap := by rfl

/-- Coordinate evaluation of `ensembleOp A`. -/
@[simp, grind =]
theorem ensembleOp_apply [Fintype d] (A : ι → κ → Matrix d d ℂ)
    (X : Matrix d d ℂ) (mk : ι × κ) :
    ensembleOp A X mk = (A mk.1 mk.2 * X).trace := by
  change (A mk.1 mk.2 * (matVecEquiv d).symm (matVecEquiv d X)).trace = (A mk.1 mk.2 * X).trace
  rw [(matVecEquiv d).symm_apply_apply]

/-- When every `A m k` is Hermitian, `ensembleOp A X (m, k) = ⟪A m k, X⟫_ℂ`. -/
theorem ensembleOp_apply_eq_inner [Fintype d] {A : ι → κ → Matrix d d ℂ}
    (hA : ∀ m k, (A m k).IsHermitian) (X : Matrix d d ℂ) (mk : ι × κ) :
    ensembleOp A X mk = ⟪A mk.1 mk.2, X⟫_ℂ := by
  rw [ensembleOp_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hA mk.1 mk.2).eq]

/-- Adjoint of `ensembleOp A` on `Matrix d d ℂ`. -/
def ensembleAdjoint [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) :
    EuclideanSpace ℂ (ι × κ) →ₗ[ℂ] Matrix d d ℂ :=
  (matVecEquiv d).symm.toLinearMap.comp (ensembleOpVec A).adjoint

/-- Adjoint identity `⟪ensembleAdjoint A y, X⟫_ℂ = ⟪y, ensembleOp A X⟫_ℂ`. -/
theorem inner_ensembleAdjoint_left [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (y : EuclideanSpace ℂ (ι × κ)) (X : Matrix d d ℂ) :
    ⟪ensembleAdjoint A y, X⟫_ℂ = ⟪y, ensembleOp A X⟫_ℂ := by
  rw [ensembleAdjoint]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← inner_matVecEquiv, (matVecEquiv d).apply_symm_apply, LinearMap.adjoint_inner_left]
  rfl

/-- Adjoint formula for the stacked POVM ensemble operator (`Eq. 9`):
`ensembleAdjoint A y = ∑ m, ∑ k, y (m, k) • A m k`. -/
theorem ensembleAdjoint_apply [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian)
    (y : EuclideanSpace ℂ (ι × κ)) :
    ensembleAdjoint A y = ∑ m : ι, ∑ k : κ, y (m, k) • A m k := by
  refine ext_inner_right ℂ fun X ↦ ?_
  rw [inner_ensembleAdjoint_left, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [sum_inner, Matrix.frobenius_inner_smul_left, RCLike.inner_apply',
    ensembleOp_apply_eq_inner hA X, mul_comm]

/-- Adjoint of `ensembleOp A` on a real ensemble vector `realEnsembleVecToC p`. -/
theorem ensembleAdjoint_realEnsembleVecToC [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (p : ι → κ → ℝ) :
    ensembleAdjoint A (realEnsembleVecToC p) =
      ∑ m : ι, ∑ k : κ, (p m k : ℂ) • A m k := by
  simp [ensembleAdjoint_apply hA]

/-- Applying `ensembleAdjoint A` to a real ensemble vector always produces a Hermitian
matrix. -/
theorem isHermitian_ensembleAdjoint_realEnsembleVecToC [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (p : ι → κ → ℝ) :
    (ensembleAdjoint A (realEnsembleVecToC p)).IsHermitian := by
  rw [ensembleAdjoint_realEnsembleVecToC hA]
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.isHermitian_zero fun m _ ↦ Finset.sum_induction _ Matrix.IsHermitian
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero fun k _ ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (hA m k).eq]

/-- Vectorized normal operator `A† ∘ A` on `EuclideanSpace ℂ (d × d)` (`Eq. 9`). -/
def ensembleGramOpVec [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) :
    EuclideanSpace ℂ (d × d) →ₗ[ℂ] EuclideanSpace ℂ (d × d) :=
  (ensembleOpVec A).adjoint ∘ₗ ensembleOpVec A

/-- Definitional unfolding of `ensembleGramOpVec`. -/
theorem ensembleGramOpVec_def [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) :
    ensembleGramOpVec A = (ensembleOpVec A).adjoint ∘ₗ ensembleOpVec A := by rfl

/-- Normal operator `A† ∘ A` of a POVM ensemble on `Matrix d d ℂ` (`Eq. 9`). -/
def ensembleGramOp [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  ensembleAdjoint A ∘ₗ ensembleOp A

/-- Definitional unfolding of `ensembleGramOp`. -/
theorem ensembleGramOp_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) :
    ensembleGramOp A = ensembleAdjoint A ∘ₗ ensembleOp A := by rfl

/-- Conjugation relation between `ensembleGramOp` and `ensembleGramOpVec`. -/
theorem matVecEquiv_ensembleGramOp [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (X : Matrix d d ℂ) :
    matVecEquiv d (ensembleGramOp A X) = ensembleGramOpVec A (matVecEquiv d X) := by
  simp only [ensembleGramOp_def, ensembleGramOpVec_def, ensembleAdjoint, ensembleOp,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, (matVecEquiv d).apply_symm_apply]

/-- Explicit expansion `A† A(X) = ∑ m, ∑ k, trace (A m k * X) • A m k` (`Eq. 9`). -/
@[simp]
theorem ensembleGramOp_apply [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (X : Matrix d d ℂ) :
    ensembleGramOp A X = ∑ m : ι, ∑ k : κ, (A m k * X).trace • A m k := by
  rw [ensembleGramOp_def, LinearMap.comp_apply]
  have h1 : ensembleAdjoint A (ensembleOp A X) =
      ∑ m : ι, ∑ k : κ, (ensembleOp A X) (m, k) • A m k :=
    ensembleAdjoint_apply hA (ensembleOp A X)
  simpa only [ensembleOp_apply] using h1

/-- `ensembleGramOpVec A` is symmetric (`self-adjoint`) on `EuclideanSpace ℂ (d × d)`. -/
theorem isSymmetric_ensembleGramOpVec [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) : (ensembleGramOpVec A).IsSymmetric := by
  intro u v
  simp only [ensembleGramOpVec_def, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

/-- `⟪X, ensembleGramOp A Y⟫_ℂ = ⟪ensembleGramOp A X, Y⟫_ℂ` on `Matrix d d ℂ`. -/
theorem inner_ensembleGramOp_comm [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (X Y : Matrix d d ℂ) :
    ⟪X, ensembleGramOp A Y⟫_ℂ = ⟪ensembleGramOp A X, Y⟫_ℂ := by
  rw [← inner_matVecEquiv, ← inner_matVecEquiv, matVecEquiv_ensembleGramOp,
    matVecEquiv_ensembleGramOp]
  exact (isSymmetric_ensembleGramOpVec A (matVecEquiv d X) (matVecEquiv d Y)).symm

/-- `⟪X, ensembleGramOp A X⟫_ℂ = ‖ensembleOp A X‖ ^ 2` (nonnegative real quadratic form). -/
theorem inner_ensembleGramOp_self [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ⟪X, ensembleGramOp A X⟫_ℂ = ((‖ensembleOp A X‖ ^ 2 : ℝ) : ℂ) := by
  have hL : ⟪ensembleGramOp A X, X⟫_ℂ = ((‖ensembleOp A X‖ ^ 2 : ℝ) : ℂ) := by
    rw [ensembleGramOp_def, LinearMap.comp_apply, inner_ensembleAdjoint_left,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [inner_ensembleGramOp_comm]
  exact hL

/-- `ensembleGramOp A` commutes with conjugate transposition when every `A m k` is Hermitian. -/
theorem ensembleGramOp_conjTranspose [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (X : Matrix d d ℂ) :
    (ensembleGramOp A X)ᴴ = ensembleGramOp A Xᴴ := by
  simp only [ensembleGramOp_apply hA, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    (hA _ _).eq]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have htr : star (A m k * X).trace = (A m k * Xᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hA m k).eq,
      Matrix.trace_mul_comm]
  rw [htr]

/-- `ensembleGramOp A` maps Hermitian matrices to Hermitian matrices. -/
theorem isHermitian_ensembleGramOp [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) {X : Matrix d d ℂ}
    (hX : X.IsHermitian) :
    (ensembleGramOp A X).IsHermitian := by
  rw [Matrix.IsHermitian, ensembleGramOp_conjTranspose hA, hX.eq]

/-- A POVM ensemble `A` is *informationally (tomographically) complete* if
`rank (ensembleOp A) = D ^ 2`, where `D = Fintype.card d` (Section 2.1). -/
def IsInformationallyComplete [Fintype d] (A : ι → κ → Matrix d d ℂ) : Prop :=
  Module.finrank ℂ (LinearMap.range (ensembleOp A)) = Fintype.card d ^ 2

/-- Definitional unfolding of `IsInformationallyComplete`. -/
theorem isInformationallyComplete_def [Fintype d] (A : ι → κ → Matrix d d ℂ) :
    IsInformationallyComplete A ↔
      Module.finrank ℂ (LinearMap.range (ensembleOp A)) = Fintype.card d ^ 2 := Iff.rfl

/-- Informational completeness is equivalent to injectivity of `ensembleOp A`. -/
theorem isInformationallyComplete_iff_injective [Fintype d] (A : ι → κ → Matrix d d ℂ) :
    IsInformationallyComplete A ↔ Function.Injective (ensembleOp A) := by
  have hdim : Module.finrank ℂ (Matrix d d ℂ) = Fintype.card d ^ 2 := by
    rw [LinearEquiv.finrank_eq (matVecEquiv d), finrank_euclideanSpace, Fintype.card_prod, sq]
  rw [isInformationallyComplete_def, ← hdim]
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.finrank_range_of_inj h⟩
  have hrk := (ensembleOp A).finrank_range_add_finrank_ker
  rw [h] at hrk
  have hker0 : Module.finrank ℂ (LinearMap.ker (ensembleOp A)) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

/-- Informational completeness is equivalent to invertibility (`IsUnit`) of `ensembleGramOp A`. -/
theorem isInformationallyComplete_iff_isUnit_ensembleGramOp [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) :
    IsInformationallyComplete A ↔ IsUnit (ensembleGramOp A) := by
  rw [isInformationallyComplete_iff_injective, Module.End.isUnit_iff]
  refine ⟨fun hinj ↦ ?_, fun hbij X Y hXY ↦ ?_⟩
  · have hinjG : Function.Injective (ensembleGramOp A) := fun X Y hXY ↦ by
      apply hinj
      have hdiff : ensembleGramOp A (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
      have hnorm : ((‖ensembleOp A (X - Y)‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← inner_ensembleGramOp_self A (X - Y), hdiff, inner_zero_right]
      have h0 : ‖ensembleOp A (X - Y)‖ = 0 :=
        sq_eq_zero_iff.mp (Complex.ofReal_injective hnorm)
      rw [norm_eq_zero, map_sub, sub_eq_zero] at h0
      exact h0
    exact ⟨hinjG, (LinearMap.injective_iff_surjective).mp hinjG⟩
  · apply hbij.1
    simp [ensembleGramOp_def, hXY]

/-- Informational completeness holds if and only if the POVM operators `{A m k}` span
`Matrix d d ℂ` over `ℂ`. -/
theorem isInformationallyComplete_iff_span_eq_top [Fintype d]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) :
    IsInformationallyComplete A ↔
      Submodule.span ℂ (Set.range (fun mk : ι × κ ↦ A mk.1 mk.2)) = ⊤ := by
  rw [isInformationallyComplete_iff_injective]
  have hker : LinearMap.ker (ensembleOpVec A) =
      (Submodule.span ℂ (Set.range (fun mk : ι × κ ↦ matVecEquiv d (A mk.1 mk.2))))ᗮ := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    refine ⟨fun hv w hw ↦ ?_, fun hv ↦ ?_⟩
    · induction hw using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨mk, rfl⟩ := hmem
        have hmk : ensembleOpVec A v mk = 0 := by rw [hv]; rfl
        have heq : ensembleOpVec A v mk = ⟪matVecEquiv d (A mk.1 mk.2), v⟫_ℂ := by
          calc (A mk.1 mk.2 * (matVecEquiv d).symm v).trace
              = ((A mk.1 mk.2)ᴴ * (matVecEquiv d).symm v).trace := by rw [(hA mk.1 mk.2).eq]
            _ = ⟪A mk.1 mk.2, (matVecEquiv d).symm v⟫_ℂ :=
                (Matrix.frobenius_inner_eq_trace_conjTranspose_mul _ _).symm
            _ = ⟪matVecEquiv d (A mk.1 mk.2), v⟫_ℂ := by
                rw [← inner_matVecEquiv, (matVecEquiv d).apply_symm_apply]
        rw [← heq]
        exact hmk
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
      | smul a _ _ ih => rw [inner_smul_left, ih, mul_zero]
    · ext mk
      have h1 := hv (matVecEquiv d (A mk.1 mk.2)) (Submodule.subset_span ⟨mk, rfl⟩)
      have heq : ensembleOpVec A v mk = ⟪matVecEquiv d (A mk.1 mk.2), v⟫_ℂ := by
        calc (A mk.1 mk.2 * (matVecEquiv d).symm v).trace
            = ((A mk.1 mk.2)ᴴ * (matVecEquiv d).symm v).trace := by rw [(hA mk.1 mk.2).eq]
          _ = ⟪A mk.1 mk.2, (matVecEquiv d).symm v⟫_ℂ :=
              (Matrix.frobenius_inner_eq_trace_conjTranspose_mul _ _).symm
          _ = ⟪matVecEquiv d (A mk.1 mk.2), v⟫_ℂ := by
              rw [← inner_matVecEquiv, (matVecEquiv d).apply_symm_apply]
      change ensembleOpVec A v mk = 0
      rw [heq]
      exact h1
  have hinj_iff : Function.Injective (ensembleOp A) ↔ Function.Injective (ensembleOpVec A) := by
    rw [ensembleOp_def]
    refine ⟨fun h u v huv ↦ ?_, fun h X Y hXY ↦ ?_⟩
    · have h1 : ensembleOpVec A ((matVecEquiv d) ((matVecEquiv d).symm u)) =
          ensembleOpVec A ((matVecEquiv d) ((matVecEquiv d).symm v)) := by
        simpa [(matVecEquiv d).apply_symm_apply] using huv
      exact (matVecEquiv d).symm.injective (h h1)
    · exact (matVecEquiv d).injective (h hXY)
  have hspan_iff :
      Submodule.span ℂ (Set.range (fun mk : ι × κ ↦ matVecEquiv d (A mk.1 mk.2))) = ⊤ ↔
        Submodule.span ℂ (Set.range (fun mk : ι × κ ↦ A mk.1 mk.2)) = ⊤ := by
    have hmap :
        Submodule.map (matVecEquiv d).toLinearMap
          (Submodule.span ℂ (Set.range (fun mk : ι × κ ↦ A mk.1 mk.2))) =
          Submodule.span ℂ (Set.range (fun mk : ι × κ ↦ matVecEquiv d (A mk.1 mk.2))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    refine ⟨fun h ↦ Submodule.map_injective_of_injective (matVecEquiv d).injective ?_, fun h ↦ ?_⟩
    · rw [h, Submodule.map_top, LinearEquiv.range]
    · rw [h, Submodule.map_top, LinearEquiv.range]
  rw [hinj_iff, ← LinearMap.ker_eq_bot, hker, ← hspan_iff]
  refine ⟨fun hbot ↦ ?_, fun htop ↦ by simp [htop]⟩
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ _), hbot,
    Submodule.bot_orthogonal_eq_top]

end LinearMeasurementMaps

section RankOneUnitaryPOVM

variable {d : Type*}

/-- Rank-1 POVM element `u_k u_k†` associated with row `k` of a unitary matrix
`U = [u_1 ... u_D]†`, so `u_k = U† e_k` has `i`-th entry `star (U k i)`. -/
def rankOnePOVMOfUnitary (U : Matrix d d ℂ) (k : d) : Matrix d d ℂ :=
  Matrix.vecMulVec (fun i ↦ star (U k i)) (fun j ↦ U k j)

/-- Definitional unfolding of `rankOnePOVMOfUnitary`. -/
theorem rankOnePOVMOfUnitary_def (U : Matrix d d ℂ) (k : d) :
    rankOnePOVMOfUnitary U k = Matrix.vecMulVec (fun i ↦ star (U k i)) (fun j ↦ U k j) := by rfl

/-- Entrywise evaluation of `rankOnePOVMOfUnitary`. -/
@[simp, grind =]
theorem rankOnePOVMOfUnitary_apply (U : Matrix d d ℂ) (k i j : d) :
    rankOnePOVMOfUnitary U k i j = star (U k i) * U k j := by rfl

/-- Every `rankOnePOVMOfUnitary U k` is positive semidefinite. -/
theorem posSemidef_rankOnePOVMOfUnitary [Finite d] (U : Matrix d d ℂ) (k : d) :
    (rankOnePOVMOfUnitary U k).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (fun i ↦ star (U k i))
  convert h using 1
  ext i j
  simp [rankOnePOVMOfUnitary_apply, Matrix.vecMulVec_apply]

/-- Every `rankOnePOVMOfUnitary U k` is Hermitian. -/
theorem isHermitian_rankOnePOVMOfUnitary [Finite d] (U : Matrix d d ℂ) (k : d) :
    (rankOnePOVMOfUnitary U k).IsHermitian :=
  (posSemidef_rankOnePOVMOfUnitary U k).isHermitian

/-- For any unitary `U ∈ Matrix.unitaryGroup d ℂ`, `rankOnePOVMOfUnitary U` is a POVM. -/
theorem isPOVM_rankOnePOVMOfUnitary [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    Matrix.IsPOVM (rankOnePOVMOfUnitary U) := by
  refine ⟨posSemidef_rankOnePOVMOfUnitary U, ?_⟩
  have hstar : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hU)
  ext i j
  simp only [Matrix.sum_apply, rankOnePOVMOfUnitary_apply]
  rw [← hstar]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Each element of a unitary rank-1 POVM has trace `1`. -/
theorem trace_rankOnePOVMOfUnitary [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (k : d) :
    (rankOnePOVMOfUnitary U k).trace = 1 := by
  have hmul : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have hkk : (U * Uᴴ) k k = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, rankOnePOVMOfUnitary_apply]
  rw [← hkk]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- `Eq. 3` (`Probability of rank-1 orth POVM`): for `A_k = u_k u_k†`,
`bornProb (rankOnePOVMOfUnitary U) ρ k = Re((U * ρ * Uᴴ) k k)`. -/
theorem bornProb_rankOnePOVMOfUnitary [Fintype d] (U ρ : Matrix d d ℂ) (k : d) :
    bornProb (rankOnePOVMOfUnitary U) ρ k = ((U * ρ * Uᴴ) k k).re := by
  rw [bornProb_apply]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [Matrix.mul_apply, rankOnePOVMOfUnitary_apply]
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `Eq. 11` (`eq:Aadjoint-rank-one`): in the single-shot regime where `p` is the one-hot
vector `Pi.single k₀ 1`, `povmAdjoint (rankOnePOVMOfUnitary U) (realVecToC p)` equals
`(Uᴴ *ᵥ p) (Uᴴ *ᵥ p)†`. -/
theorem povmAdjoint_oneHot_rankOne [Fintype d] [DecidableEq d] (U : Matrix d d ℂ) (k₀ : d) :
    povmAdjoint (rankOnePOVMOfUnitary U) (realVecToC (Pi.single k₀ 1)) =
      Matrix.vecMulVec (Uᴴ *ᵥ (Pi.single k₀ (1 : ℂ)))
        (star (Uᴴ *ᵥ (Pi.single k₀ (1 : ℂ)))) := by
  rw [povmAdjoint_realVecToC (isHermitian_rankOnePOVMOfUnitary U)]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.conjTranspose_apply, RCLike.star_def]
  simp [apply_ite ((↑) : ℝ → ℂ)]

end RankOneUnitaryPOVM

end Papers.arxiv_2310_16921
