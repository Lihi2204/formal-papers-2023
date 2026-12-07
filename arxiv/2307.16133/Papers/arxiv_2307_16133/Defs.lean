module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import PaperLib.Combinatorics.SpectralGraph.HeatKernel
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Quantum Walk, Phase Oracle, and Graph Symmetry Definitions

Core operators and basic algebraic properties for the formalization of
Wang, Jiang, Feng, and Li, *Universal approach to deterministic spatial search via alternating
quantum walks* (`arXiv:2307.16133v4`, `main.tex`).

## Main definitions

* `Papers.arxiv_2307_16133.uniformState`: uniform superposition `|s⟩ = N^{-1/2} ∑_v |v⟩`.
* `Papers.arxiv_2307_16133.rankOneOp`: rank-one operator `|u⟩⟨u|`.
* `Papers.arxiv_2307_16133.phaseOp`: phase shift `I - (1 - exp(-iθ)) |u⟩⟨u|`.
* `Papers.arxiv_2307_16133.walkOp`: continuous-time quantum walk `exp(-iHt)`.
* `Papers.arxiv_2307_16133.groverPhaseProd`: alternating product `∏_{k=1}^p U₁(π) U₂(β_k)`.
* `Papers.arxiv_2307_16133.altWalkProd`: alternating product
  `∏_{k=1}^p exp(-iθ_k |m⟩⟨m|) exp(-iHt_k)`.
* `Papers.arxiv_2307_16133.altSearchProd`: reversed alternating product
  `∏_{k=1}^p exp(-iHt_k) exp(-iθ_k |m⟩⟨m|)`.
* `Papers.arxiv_2307_16133.setGcd`: gcd of all nonzero elements of a finite set of integers
  (defaulting to `1` when none exist), as defined on `main.tex:135`.
* `Papers.arxiv_2307_16133.IsVertexTransitive`: vertex-transitivity of a simple graph
  (`main.tex:221`).

## Main results

* `Papers.arxiv_2307_16133.walkOp_rankOneOp`: `exp(-iθ |u⟩⟨u|) = I - (1 - exp(-iθ)) |u⟩⟨u|`
  for every unit vector `u`.
* `Papers.arxiv_2307_16133.conj_phaseOp_eq_phaseOp`: unitary conjugation identity
  `A (I - (1 - exp(-iθ)) |u⟩⟨u|) Aᴴ = I - (1 - exp(-iθ)) |Au⟩⟨Au|` (`main.tex:303`).
* `Papers.arxiv_2307_16133.altWalkProd_conjTranspose_eq_altSearchProd`: time-reversal adjoint
  of `altWalkProd` yields `altSearchProd` (`main.tex:374`).
* `Papers.arxiv_2307_16133.walkOp_lapMatrix_iso`: graph-isomorphism equivariance of the
  Laplacian continuous-time quantum walk.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Uniform Superposition and Basis States -/

section States

/-- The uniform superposition state `|s⟩ = (1 / √|V|) ∑_{v ∈ V} |v⟩` in `EuclideanSpace ℂ V`. -/
noncomputable def uniformState (V : Type*) [Fintype V] : EuclideanSpace ℂ V :=
  WithLp.toLp 2 (fun _ : V ↦ ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℂ))

@[simp]
theorem uniformState_apply {V : Type*} [Fintype V] (v : V) :
    (uniformState V).ofLp v = ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℂ) := by rfl

/-- The uniform superposition state has unit norm on any nonempty finite vertex set. -/
theorem norm_uniformState {V : Type*} [Fintype V] [Nonempty V] : ‖uniformState V‖ = 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖uniformState V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ‖((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℂ)‖ ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hcard_pos.le]
    simp only [uniformState_apply, hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  nlinarith [norm_nonneg (uniformState V)]

/-- Inner product of a computational basis state `|m⟩` with the uniform state `|s⟩`. -/
theorem inner_ket_uniformState {V : Type*} [Fintype V] [DecidableEq V] (m : V) :
    ⟪ket m, uniformState V⟫_ℂ = ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℂ) := by
  rw [PiLp.inner_apply]
  simp [ket_apply, uniformState_apply]

/-- Inner product of the uniform state `|s⟩` with a computational basis state `|m⟩`. -/
theorem inner_uniformState_ket {V : Type*} [Fintype V] [DecidableEq V] (m : V) :
    ⟪uniformState V, ket m⟫_ℂ = ((Real.sqrt (Fintype.card V : ℝ))⁻¹ : ℂ) := by
  rw [← inner_conj_symm, inner_ket_uniformState]
  simp

/-- A state equal to `|m⟩` up to global phase is measured at `m` with probability `1`. -/
theorem measureProb_singleton_eq_one_of_phase {V : Type*} [DecidableEq V]
    {ψ : EuclideanSpace ℂ V} {m : V} {γ : ℝ}
    (h : ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ) :
    measureProb ψ {m} = 1 := by
  have hψ : ψ = Complex.exp (Complex.I * (γ : ℂ)) • ket m := by
    rw [h, smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [hψ, measureProb_smul, measureProb_ket]
  simp [Complex.norm_exp_I_mul_ofReal]

end States

/-! ### 2. Rank-One Projectors, Phase Operators, and Quantum Walks -/

section Operators

/-- Coordinate evaluation of `Matrix.toEuclideanLin`. -/
private theorem toEuclideanLin_apply_ofLp {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (i : V) :
    (Matrix.toEuclideanLin M v).ofLp i = (M *ᵥ v.ofLp) i := by
  simp [Matrix.toLpLin_apply]

/-- `Matrix.toEuclideanLin` sends the identity matrix to the identity map. -/
theorem toEuclideanLin_one_apply {V : Type*} [Fintype V] [DecidableEq V]
    (v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (1 : Matrix V V ℂ) v = v := by
  ext i
  rw [toEuclideanLin_apply_ofLp, Matrix.one_mulVec]

/-- `Matrix.toEuclideanLin` converts matrix multiplication to composition. -/
theorem toEuclideanLin_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℂ) (v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  rw [toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp, ← Matrix.mulVec_mulVec]
  rfl

/-- The rank-one operator `|u⟩⟨u|` as a complex matrix on `V`. -/
noncomputable def rankOneOp {V : Type*} (u : EuclideanSpace ℂ V) : Matrix V V ℂ :=
  Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)

@[simp]
theorem rankOneOp_apply {V : Type*} (u : EuclideanSpace ℂ V) (i j : V) :
    rankOneOp u i j = u.ofLp i * star (u.ofLp j) := by rfl

/-- `|u⟩⟨u|` is Hermitian for every vector `u`. -/
theorem isHermitian_rankOneOp {V : Type*} (u : EuclideanSpace ℂ V) : (rankOneOp u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, rankOneOp_apply, mul_comm]

/-- Action of `|u⟩⟨u|` on a vector `v`: `(|u⟩⟨u|) v = ⟨u|v⟩ • u`. -/
theorem toEuclideanLin_rankOneOp {V : Type*} [Fintype V] [DecidableEq V]
    (u v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (rankOneOp u) v = ⟪u, v⟫_ℂ • u := by
  ext i
  rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
  simp only [rankOneOp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [starRingEnd_apply]
  ring

/-- Idempotence of `|u⟩⟨u|` when `‖u‖ = 1`. -/
theorem rankOneOp_mul_self {V : Type*} [Fintype V] {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) :
    rankOneOp u * rankOneOp u = rankOneOp u := by
  have hinner : ∑ k : V, star (u.ofLp k) * u.ofLp k = 1 := by
    have h1 : ⟪u, u⟫_ℂ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    rw [PiLp.inner_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, starRingEnd_apply]
    ring
  ext i j
  simp only [Matrix.mul_apply, rankOneOp_apply]
  have hsum : ∑ k : V, u.ofLp i * star (u.ofLp k) * (u.ofLp k * star (u.ofLp j)) =
      u.ofLp i * (∑ k : V, star (u.ofLp k) * u.ofLp k) * star (u.ofLp j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, hinner, mul_one]

/-- `rankOneOp` is invariant under multiplying the vector by a unit-modulus scalar. -/
theorem rankOneOp_smul_unit {V : Type*} {u : EuclideanSpace ℂ V} {c : ℂ} (hc : ‖c‖ = 1) :
    rankOneOp (c • u) = rankOneOp u := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hc]
    norm_num
  ext i j
  simp only [rankOneOp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  calc c * u.ofLp i * (star c * star (u.ofLp j))
      = (c * star c) * (u.ofLp i * star (u.ofLp j)) := by ring
    _ = u.ofLp i * star (u.ofLp j) := by rw [hcc, one_mul]

/-- The phase-shift operator `I - (1 - exp(-iθ)) |u⟩⟨u|`. -/
noncomputable def phaseOp {V : Type*} [DecidableEq V] (u : EuclideanSpace ℂ V) (θ : ℝ) :
    Matrix V V ℂ :=
  1 - (1 - Complex.exp (-Complex.I * (θ : ℂ))) • rankOneOp u

/-- `phaseOp` is invariant under multiplying `u` by a unit-modulus scalar. -/
theorem phaseOp_smul_unit {V : Type*} [DecidableEq V] {u : EuclideanSpace ℂ V} {c : ℂ}
    (hc : ‖c‖ = 1) (θ : ℝ) :
    phaseOp (c • u) θ = phaseOp u θ := by
  simp only [phaseOp, rankOneOp_smul_unit hc]

/-- `phaseOp u (-π) = phaseOp u π`. -/
theorem phaseOp_neg_pi {V : Type*} [DecidableEq V] (u : EuclideanSpace ℂ V) :
    phaseOp u (-Real.pi) = phaseOp u Real.pi := by
  have hexp₁ : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show -Complex.I * ((-Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hexp₂ : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  simp only [phaseOp, hexp₁, hexp₂]

/-- Action of `phaseOp u θ` on a vector `v`. -/
theorem toEuclideanLin_phaseOp {V : Type*} [Fintype V] [DecidableEq V]
    (u v : EuclideanSpace ℂ V) (θ : ℝ) :
    Matrix.toEuclideanLin (phaseOp u θ) v =
      v - ((1 - Complex.exp (-Complex.I * (θ : ℂ))) * ⟪u, v⟫_ℂ) • u := by
  simp only [phaseOp, map_sub, map_smul, LinearMap.sub_apply, toEuclideanLin_one_apply,
    LinearMap.smul_apply, toEuclideanLin_rankOneOp, smul_smul]

/-- `phaseOp u 0 = 1`. -/
@[simp]
theorem phaseOp_zero {V : Type*} [DecidableEq V] (u : EuclideanSpace ℂ V) :
    phaseOp u 0 = 1 := by
  simp [phaseOp]

/-- `phaseOp u π = I - 2 |u⟩⟨u|`. -/
theorem phaseOp_pi {V : Type*} [DecidableEq V] (u : EuclideanSpace ℂ V) :
    phaseOp u Real.pi = 1 - (2 : ℂ) • rankOneOp u := by
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  simp only [phaseOp, hexp]
  norm_num

/-- `phaseOp u θ` multiplies `u` by `exp(-iθ)` when `‖u‖ = 1`. -/
theorem toEuclideanLin_phaseOp_self {V : Type*} [Fintype V] [DecidableEq V]
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) (θ : ℝ) :
    Matrix.toEuclideanLin (phaseOp u θ) u = Complex.exp (-Complex.I * (θ : ℂ)) • u := by
  rw [toEuclideanLin_phaseOp]
  have hinner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  rw [hinner, mul_one, sub_smul, one_smul, sub_sub_cancel]

/-- `phaseOp u θ` fixes every vector orthogonal to `u`. -/
theorem toEuclideanLin_phaseOp_of_inner_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {u v : EuclideanSpace ℂ V} (huv : ⟪u, v⟫_ℂ = 0) (θ : ℝ) :
    Matrix.toEuclideanLin (phaseOp u θ) v = v := by
  rw [toEuclideanLin_phaseOp, huv, mul_zero, zero_smul, sub_zero]

/-- Multiplicative law for `phaseOp` on a unit vector:
`phaseOp u α * phaseOp u β = phaseOp u (α + β)`. -/
theorem phaseOp_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) (α β : ℝ) :
    phaseOp u α * phaseOp u β = phaseOp u (α + β) := by
  simp only [phaseOp, mul_sub, sub_mul, one_mul, mul_one, smul_mul_smul_comm,
    rankOneOp_mul_self hu]
  have hexp : Complex.exp (-Complex.I * ((α + β : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- Conjugate transpose of `phaseOp`: `(phaseOp u θ)ᴴ = phaseOp u (-θ)`. -/
@[simp]
theorem phaseOp_conjTranspose {V : Type*} [DecidableEq V] (u : EuclideanSpace ℂ V) (θ : ℝ) :
    (phaseOp u θ)ᴴ = phaseOp u (-θ) := by
  have hstar : star (Complex.exp (-Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I]
  simp only [phaseOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, (isHermitian_rankOneOp u).eq, star_sub, star_one, hstar]

/-- Right unitarity of `phaseOp`: `phaseOp u θ * (phaseOp u θ)ᴴ = 1`. -/
theorem phaseOp_mul_conjTranspose {V : Type*} [Fintype V] [DecidableEq V]
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) (θ : ℝ) :
    phaseOp u θ * (phaseOp u θ)ᴴ = 1 := by
  rw [phaseOp_conjTranspose, phaseOp_mul hu, add_neg_cancel, phaseOp_zero]

/-- Left unitarity of `phaseOp`: `(phaseOp u θ)ᴴ * phaseOp u θ = 1`. -/
theorem phaseOp_conjTranspose_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) (θ : ℝ) :
    (phaseOp u θ)ᴴ * phaseOp u θ = 1 := by
  rw [phaseOp_conjTranspose, phaseOp_mul hu, neg_add_cancel, phaseOp_zero]

/-- Involution law: `phaseOp u π * phaseOp u π = 1` when `‖u‖ = 1`. -/
theorem phaseOp_pi_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) :
    phaseOp u Real.pi * phaseOp u Real.pi = 1 := by
  rw [phaseOp_mul hu]
  have hexp : Complex.exp (-Complex.I * ((Real.pi + Real.pi : ℝ) : ℂ)) = 1 := by
    have h : -Complex.I * ((Real.pi + Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [phaseOp, hexp, sub_self, zero_smul, sub_zero]

/-- Continuous-time quantum walk operator `exp(-i H t)` generated by Hamiltonian `H`. -/
noncomputable def walkOp {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix V V ℂ) (t : ℝ) :
    Matrix V V ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- At time `0`, `walkOp H 0 = 1`. -/
@[simp]
theorem walkOp_zero {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix V V ℂ) :
    walkOp H 0 = 1 := by
  simp [walkOp, NormedSpace.exp_zero]

/-- One-parameter group law: `walkOp H (s + t) = walkOp H s * walkOp H t`. -/
theorem walkOp_add {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix V V ℂ) (s t : ℝ) :
    walkOp H (s + t) = walkOp H s * walkOp H t := by
  rw [walkOp, walkOp, walkOp, ← Matrix.exp_add_of_commute]
  · congr 1; push_cast; rw [mul_add, add_smul]
  · exact ((Commute.refl H).smul_left _).smul_right _

/-- Scaling a Hamiltonian rescales walk time: `walkOp (c • H) t = walkOp H (c * t)`. -/
theorem walkOp_smul_real {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (c t : ℝ) :
    walkOp ((c : ℂ) • H) t = walkOp H (c * t) := by
  simp only [walkOp, smul_smul]
  congr 1
  have h : -Complex.I * (t : ℂ) * (c : ℂ) = -Complex.I * ((c * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [h]

/-- For Hermitian `H`, `(walkOp H t)ᴴ = walkOp H (-t)`. -/
theorem walkOp_conjTranspose {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (walkOp H t)ᴴ = walkOp H (-t) := by
  rw [walkOp, walkOp, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp [Complex.conj_I]

/-- Right unitarity of `walkOp H t` for Hermitian `H`. -/
theorem walkOp_mul_conjTranspose {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    walkOp H t * (walkOp H t)ᴴ = 1 := by
  rw [walkOp_conjTranspose hH, ← walkOp_add, add_neg_cancel, walkOp_zero]

/-- Left unitarity of `walkOp H t` for Hermitian `H`. -/
theorem walkOp_conjTranspose_mul {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (walkOp H t)ᴴ * walkOp H t = 1 := by
  rw [walkOp_conjTranspose hH, ← walkOp_add, neg_add_cancel, walkOp_zero]

/-- Action of `walkOp H t` on an eigenvector `v` of `H` with eigenvalue `μ`:
`exp(-iHt) v = exp(-iμt) v`. -/
theorem toEuclideanLin_walkOp_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} {v : EuclideanSpace ℂ V} {μ : ℂ}
    (hv : Matrix.toEuclideanLin H v = μ • v) (t : ℝ) :
    Matrix.toEuclideanLin (walkOp H t) v = Complex.exp (-Complex.I * (t : ℂ) * μ) • v := by
  have hpow : ∀ k : ℕ,
      Matrix.toEuclideanLin (((-Complex.I * (t : ℂ)) • H) ^ k) v =
        (-Complex.I * (t : ℂ) * μ) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply, ih,
        map_smul, hv, smul_smul, smul_smul, pow_succ']
      congr 1
      ring
  let A : Matrix V V ℂ := (-Complex.I * (t : ℂ)) • H
  have hentry : ∃ E : Matrix V V ℂ, ∀ i j : V,
      HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • A ^ k) i j) (E i j) := by
    open scoped Matrix.Norms.Operator in
    refine ⟨NormedSpace.exp A, fun i j ↦ ?_⟩
    · open scoped Matrix.Norms.Operator in
      have hhas := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) A
      open scoped Matrix.Norms.Operator in
      let eij : Matrix V V ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      open scoped Matrix.Norms.Operator in
      have hcont : Continuous eij := eij.continuous_of_finiteDimensional
      open scoped Matrix.Norms.Operator in
      have hm := hhas.map eij.toAddMonoidHom hcont
      open scoped Matrix.Norms.Operator in
      have hm' : HasSum (fun k ↦ ((k.factorial : ℚ)⁻¹ • A ^ k) i j) (NormedSpace.exp A i j) := by
        simpa only [NormedSpace.expSeries_apply_eq] using
          (show HasSum (fun k ↦ (NormedSpace.expSeries ℚ (Matrix V V ℂ) k fun _ ↦ A) i j)
            (NormedSpace.exp A i j) from hm)
      exact hm'
  obtain ⟨E, hE⟩ := hentry
  have hEq : walkOp H t = E := by
    have hE_mat : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • A ^ k) E :=
      Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ hE i j
    rw [walkOp, NormedSpace.exp_eq_tsum_rat]
    exact hE_mat.tsum_eq
  ext i
  have h1 : HasSum (fun k : ℕ ↦ (((k.factorial : ℚ)⁻¹ • A ^ k) *ᵥ v.ofLp) i)
      ((walkOp H t *ᵥ v.ofLp) i) := by
    rw [hEq]
    simpa [Matrix.mulVec, dotProduct] using
      hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ (hE i j).mul_right (v.ofLp j)
  have h2 : ∀ k : ℕ, (((k.factorial : ℚ)⁻¹ • A ^ k) *ᵥ v.ofLp) i =
      ((k.factorial : ℚ)⁻¹ • (-Complex.I * (t : ℂ) * μ) ^ k) * v.ofLp i := fun k ↦ by
    have hq : ((k.factorial : ℚ)⁻¹ : ℚ) • A ^ k =
        (((k.factorial : ℚ)⁻¹ : ℚ) : ℂ) • A ^ k :=
      (Rat.cast_smul_eq_qsmul ℂ _ _).symm
    have hvec := congrArg (fun x : EuclideanSpace ℂ V ↦ x.ofLp i) (hpow k)
    rw [toEuclideanLin_apply_ofLp] at hvec
    rw [hq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hvec]
    simp [Rat.smul_def, mul_assoc]
  have h3 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • (-Complex.I * (t : ℂ) * μ) ^ k) * v.ofLp i)
      (Complex.exp (-Complex.I * (t : ℂ) * μ) * v.ofLp i) := by
    have hexp : HasSum
        (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (-Complex.I * (t : ℂ) * μ) ^ k)
        (Complex.exp (-Complex.I * (t : ℂ) * μ)) := by
      simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
        NormedSpace.expSeries_div_hasSum_exp (-Complex.I * (t : ℂ) * μ)
    exact hexp.mul_right (v.ofLp i)
  rw [toEuclideanLin_apply_ofLp]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact (by simpa only [h2] using h1 : HasSum _ _).unique h3

/-- For every unit vector `u`, the exponential search operator `exp(-iθ |u⟩⟨u|)` equals
`phaseOp u θ = I - (1 - exp(-iθ)) |u⟩⟨u|`. -/
theorem walkOp_rankOneOp {V : Type*} [Fintype V] [DecidableEq V]
    {u : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) (θ : ℝ) :
    walkOp (rankOneOp u) θ = phaseOp u θ := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hinner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  set c : ℂ := ⟪u, v⟫_ℂ
  set w : EuclideanSpace ℂ V := v - c • u
  have hv_decomp : v = c • u + w := by simp [w]
  have hu_eig : Matrix.toEuclideanLin (rankOneOp u) u = (1 : ℂ) • u := by
    rw [toEuclideanLin_rankOneOp, hinner]
  have hw_orth : ⟪u, w⟫_ℂ = 0 := by
    simp only [w, c, inner_sub_right, inner_smul_right, hinner, mul_one, sub_self]
  have hw_eig : Matrix.toEuclideanLin (rankOneOp u) w = (0 : ℂ) • w := by
    rw [toEuclideanLin_rankOneOp, hw_orth, zero_smul, zero_smul]
  have hlhs : Matrix.toEuclideanLin (walkOp (rankOneOp u) θ) v =
      (c * Complex.exp (-Complex.I * (θ : ℂ))) • u + w := by
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, toEuclideanLin_walkOp_of_eigenvector hu_eig,
      toEuclideanLin_walkOp_of_eigenvector hw_eig, mul_one, mul_zero, Complex.exp_zero,
      one_smul, smul_smul]
  have hrhs : Matrix.toEuclideanLin (phaseOp u θ) v =
      (c * Complex.exp (-Complex.I * (θ : ℂ))) • u + w := by
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, toEuclideanLin_phaseOp_self hu,
      toEuclideanLin_phaseOp_of_inner_eq_zero hw_orth, smul_smul]
  exact congrArg (fun x : EuclideanSpace ℂ V ↦ x.ofLp i) (hlhs.trans hrhs.symm)

/-- Unitary matrix preserves the Euclidean inner product. -/
theorem inner_toEuclideanLin_of_unitary {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : Aᴴ * A = 1) (u v : EuclideanSpace ℂ V) :
    ⟪Matrix.toEuclideanLin A u, Matrix.toEuclideanLin A v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have h1 : ⟪Matrix.toEuclideanLin A u, Matrix.toEuclideanLin A v⟫_ℂ =
      ⟪u, Matrix.toEuclideanLin (Aᴴ * A) v⟫_ℂ := by
    rw [toEuclideanLin_mul_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_apply_ofLp, Matrix.mulVec,
      dotProduct, Matrix.conjTranspose_apply, starRingEnd_apply, star_sum, star_mul']
    calc ∑ i : V, (∑ k : V, A i k * v.ofLp k) * ∑ j : V, star (A i j) * star (u.ofLp j)
        = ∑ i : V, ∑ j : V, (∑ k : V, A i k * v.ofLp k) * (star (A i j) * star (u.ofLp j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ j : V, ∑ i : V, (star (A i j) * ∑ k : V, A i k * v.ofLp k) * star (u.ofLp j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : V, (∑ i : V, star (A i j) * ∑ k : V, A i k * v.ofLp k) * star (u.ofLp j) := by
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
  rw [h1, hA, toEuclideanLin_one_apply]

/-- Unitary matrix preserves norms. -/
theorem norm_toEuclideanLin_of_unitary {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : Aᴴ * A = 1) (u : EuclideanSpace ℂ V) :
    ‖Matrix.toEuclideanLin A u‖ = ‖u‖ := by
  have hsq : ‖Matrix.toEuclideanLin A u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := inner_toEuclideanLin_of_unitary hA u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A u), norm_nonneg u]

/-- **Unnumbered Eq. (`main.tex:303`)**: Conjugating `phaseOp u θ` by a unitary matrix `A` yields
`phaseOp (A u) θ`. -/
theorem conj_phaseOp_eq_phaseOp {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A * Aᴴ = 1) (hA' : Aᴴ * A = 1)
    (u : EuclideanSpace ℂ V) (θ : ℝ) :
    A * phaseOp u θ * Aᴴ = phaseOp (Matrix.toEuclideanLin A u) θ := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hvec : Matrix.toEuclideanLin (A * phaseOp u θ * Aᴴ) v =
      Matrix.toEuclideanLin (phaseOp (Matrix.toEuclideanLin A u) θ) v := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_phaseOp,
      map_sub, map_smul, toEuclideanLin_phaseOp]
    have hAA' : Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᴴ v) = v := by
      rw [← toEuclideanLin_mul_apply, hA, toEuclideanLin_one_apply]
    have hinner : ⟪u, Matrix.toEuclideanLin Aᴴ v⟫_ℂ = ⟪Matrix.toEuclideanLin A u, v⟫_ℂ := by
      rw [← inner_toEuclideanLin_of_unitary hA' u (Matrix.toEuclideanLin Aᴴ v), hAA']
    rw [hAA', hinner]
  exact congrArg (fun x : EuclideanSpace ℂ V ↦ x.ofLp i) hvec

end Operators

/-! ### 3. Alternating Quantum Walk and Grover Products -/

section Products

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered matrix product `∏_{k=0}^{p-1} f k = f 0 * f 1 * ... * f (p - 1)`. -/
def finProd {p : ℕ} (f : Fin p → Matrix V V ℂ) : Matrix V V ℂ :=
  ((List.finRange p).map f).prod

@[simp]
theorem finProd_zero (f : Fin 0 → Matrix V V ℂ) : finProd f = 1 := by rfl

/-- Single-factor `finProd`. -/
@[simp]
theorem finProd_one (f : Fin 1 → Matrix V V ℂ) : finProd f = f 0 := by
  simp [finProd, List.finRange_succ]

/-- Left-peeling law for `finProd`. -/
theorem finProd_succ {p : ℕ} (f : Fin (p + 1) → Matrix V V ℂ) :
    finProd f = f 0 * finProd (fun k ↦ f k.succ) := by
  simp [finProd, List.finRange_succ, List.map_map, Function.comp_def]

/-- `finProd` on `Fin.cons`. -/
theorem finProd_cons {p : ℕ} (M : Matrix V V ℂ) (f : Fin p → Matrix V V ℂ) :
    finProd (Fin.cons M f) = M * finProd f := by
  rw [finProd_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- Pointwise congruence for `finProd`. -/
theorem finProd_congr {p q : ℕ} (h : p = q) {f : Fin p → Matrix V V ℂ} {g : Fin q → Matrix V V ℂ}
    (hfg : ∀ k : Fin p, f k = g (Fin.cast h k)) :
    finProd f = finProd g := by
  subst h
  congr 1
  funext k
  exact hfg k

/-- Unitarity of `finProd` when every factor is unitary. -/
theorem finProd_unitary {p : ℕ} {f : Fin p → Matrix V V ℂ}
    (hf₁ : ∀ k, f k * (f k)ᴴ = 1) (hf₂ : ∀ k, (f k)ᴴ * f k = 1) :
    finProd f * (finProd f)ᴴ = 1 ∧ (finProd f)ᴴ * finProd f = 1 := by
  have hlist : ∀ L : List (Matrix V V ℂ),
      (∀ M ∈ L, M * Mᴴ = 1 ∧ Mᴴ * M = 1) → L.prod * L.prodᴴ = 1 ∧ L.prodᴴ * L.prod = 1 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons M Ms ih =>
      intro hM
      obtain ⟨hM₁, hM₂⟩ := hM M (List.mem_cons_self ..)
      obtain ⟨hMs₁, hMs₂⟩ := ih fun N hN ↦ hM N (List.mem_cons_of_mem M hN)
      simp only [List.prod_cons, Matrix.conjTranspose_mul]
      constructor
      · calc M * Ms.prod * (Ms.prodᴴ * Mᴴ) = M * (Ms.prod * Ms.prodᴴ) * Mᴴ := by
              simp [Matrix.mul_assoc]
          _ = 1 := by rw [hMs₁, Matrix.mul_one, hM₁]
      · calc Ms.prodᴴ * Mᴴ * (M * Ms.prod) = Ms.prodᴴ * (Mᴴ * M) * Ms.prod := by
              simp [Matrix.mul_assoc]
          _ = 1 := by rw [hM₂, Matrix.mul_one, hMs₂]
  refine hlist _ fun M hM ↦ ?_
  rw [List.mem_map] at hM
  obtain ⟨k, _, rfl⟩ := hM
  exact ⟨hf₁ k, hf₂ k⟩

/-- Reversed conjugate transpose of `finProd`. -/
theorem finProd_conjTranspose {p : ℕ} (f : Fin p → Matrix V V ℂ) :
    (finProd f)ᴴ = finProd (fun k : Fin p ↦ (f k.rev)ᴴ) := by
  have hrev_list : ∀ L : List (Matrix V V ℂ),
      L.prodᴴ = (L.reverse.map Matrix.conjTranspose).prod := by
    intro L
    induction L with
    | nil => simp
    | cons M Ms ih => simp [List.prod_cons, Matrix.conjTranspose_mul, ih]
  rw [finProd, finProd, hrev_list, List.map_reverse, List.map_map, ← List.map_reverse]
  have hfin : (List.finRange p).reverse = (List.finRange p).map Fin.rev := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        List.getElem_map]
      ext
      simp only [Fin.rev, Fin.val_cast, Fin.val_mk]
      omega
  rw [hfin, List.map_map]
  rfl

/-- Constant-factor `finProd` equals a matrix power. -/
theorem finProd_const (p : ℕ) (M : Matrix V V ℂ) :
    finProd (fun _ : Fin p ↦ M) = M ^ p := by
  simp only [finProd, List.map_const', List.length_finRange, List.prod_replicate]

/-- Concatenating two `finProd` sequences via `Fin.append`. -/
theorem finProd_append {p q : ℕ} (f : Fin p → Matrix V V ℂ) (g : Fin q → Matrix V V ℂ) :
    finProd (Fin.append f g) = finProd f * finProd g := by
  simp only [finProd]
  have hsplit : List.finRange (p + q) =
      (List.finRange p).map (Fin.castAdd q) ++ (List.finRange q).map (Fin.natAdd p) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      by_cases hi : i < p
      · simp [List.getElem_append_left, hi]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_finRange, List.length_map, List.length_finRange,
          List.getElem_map, Fin.natAdd]
        ext
        simp only [Fin.val_cast]
        omega
  rw [hsplit, List.map_append, List.prod_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    exact List.map_congr_left fun k _ ↦ by simp [Fin.append_left]
  · congr 1
    exact List.map_congr_left fun k _ ↦ by simp [Fin.append_right]

/-- `finProd` on `Fin.snoc`. -/
theorem finProd_snoc {p : ℕ} (f : Fin p → Matrix V V ℂ) (M : Matrix V V ℂ) :
    finProd (Fin.snoc f M) = finProd f * M := by
  have hcast : (Fin.snoc f M : Fin (p + 1) → Matrix V V ℂ) = Fin.append f (fun _ : Fin 1 ↦ M) := by
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Fin.snoc_last]
      change M = Fin.append f (fun _ : Fin 1 ↦ M) (Fin.natAdd p 0)
      rw [Fin.append_right]
    · simp only [Fin.snoc_castSucc]
      change f i = Fin.append f (fun _ : Fin 1 ↦ M) (Fin.castAdd 1 i)
      rw [Fin.append_left]
  rw [hcast, finProd_append, finProd_one]

/-- Alternating Grover-type product `∏_{k=1}^p U₁(π) U₂(β_k)` from Lemma 1 (`main.tex:104`). -/
noncomputable def groverPhaseProd (s m : EuclideanSpace ℂ V) {p : ℕ} (β : Fin p → ℝ) :
    Matrix V V ℂ :=
  finProd fun k ↦ phaseOp s Real.pi * phaseOp m (β k)

/-- Zero-step `groverPhaseProd` equals the identity matrix. -/
@[simp]
theorem groverPhaseProd_zero (s m : EuclideanSpace ℂ V) (β : Fin 0 → ℝ) :
    groverPhaseProd s m β = 1 := by
  simp [groverPhaseProd]

/-- One-step `groverPhaseProd`. -/
@[simp]
theorem groverPhaseProd_one (s m : EuclideanSpace ℂ V) (β : Fin 1 → ℝ) :
    groverPhaseProd s m β = phaseOp s Real.pi * phaseOp m (β 0) := by
  simp [groverPhaseProd]

/-- Left-peeling law for `groverPhaseProd`. -/
theorem groverPhaseProd_succ (s m : EuclideanSpace ℂ V) {p : ℕ} (β : Fin (p + 1) → ℝ) :
    groverPhaseProd s m β =
      phaseOp s Real.pi * phaseOp m (β 0) * groverPhaseProd s m (fun k ↦ β k.succ) := by
  exact finProd_succ (fun k ↦ phaseOp s Real.pi * phaseOp m (β k))

/-- `groverPhaseProd` on `Fin.cons`. -/
theorem groverPhaseProd_cons (s m : EuclideanSpace ℂ V) {p : ℕ} (β₀ : ℝ) (β : Fin p → ℝ) :
    groverPhaseProd s m (Fin.cons β₀ β) =
      phaseOp s Real.pi * phaseOp m β₀ * groverPhaseProd s m β := by
  rw [groverPhaseProd_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- `groverPhaseProd` is unitary whenever `s` and `m` are unit vectors. -/
theorem groverPhaseProd_unitary {s m : EuclideanSpace ℂ V} (hs : ‖s‖ = 1) (hm : ‖m‖ = 1)
    {p : ℕ} (β : Fin p → ℝ) :
    groverPhaseProd s m β * (groverPhaseProd s m β)ᴴ = 1 ∧
      (groverPhaseProd s m β)ᴴ * groverPhaseProd s m β = 1 := by
  refine finProd_unitary (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [Matrix.conjTranspose_mul]
    calc phaseOp s Real.pi * phaseOp m (β k) * ((phaseOp m (β k))ᴴ * (phaseOp s Real.pi)ᴴ)
        = phaseOp s Real.pi * (phaseOp m (β k) * (phaseOp m (β k))ᴴ) * (phaseOp s Real.pi)ᴴ := by
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [phaseOp_mul_conjTranspose hm, Matrix.mul_one, phaseOp_mul_conjTranspose hs]
  · rw [Matrix.conjTranspose_mul]
    calc (phaseOp m (β k))ᴴ * (phaseOp s Real.pi)ᴴ * (phaseOp s Real.pi * phaseOp m (β k))
        = (phaseOp m (β k))ᴴ * ((phaseOp s Real.pi)ᴴ * phaseOp s Real.pi) * phaseOp m (β k) := by
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [phaseOp_conjTranspose_mul hs, Matrix.mul_one, phaseOp_conjTranspose_mul hm]

/-- Conjugate transpose of `groverPhaseProd`. -/
theorem groverPhaseProd_conjTranspose (s m : EuclideanSpace ℂ V) {p : ℕ} (β : Fin p → ℝ) :
    (groverPhaseProd s m β)ᴴ =
      finProd fun k : Fin p ↦ phaseOp m (-β k.rev) * phaseOp s Real.pi := by
  rw [groverPhaseProd, finProd_conjTranspose]
  congr 1
  funext k
  rw [Matrix.conjTranspose_mul, phaseOp_conjTranspose, phaseOp_conjTranspose, phaseOp_neg_pi]

/-- Alternating phase-walk product `∏_{k=1}^p exp(-iθ_k |m⟩⟨m|) exp(-iHt_k)`
(`main.tex:131, 241, 295`). -/
noncomputable def altWalkProd (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ t : Fin p → ℝ) :
    Matrix V V ℂ :=
  finProd fun k ↦ phaseOp (ket m) (θ k) * walkOp H (t k)

/-- Zero-step `altWalkProd` equals the identity matrix. -/
@[simp]
theorem altWalkProd_zero (H : Matrix V V ℂ) (m : V) (θ t : Fin 0 → ℝ) :
    altWalkProd H m θ t = 1 := by
  simp [altWalkProd]

/-- One-step `altWalkProd`. -/
@[simp]
theorem altWalkProd_one (H : Matrix V V ℂ) (m : V) (θ t : Fin 1 → ℝ) :
    altWalkProd H m θ t = phaseOp (ket m) (θ 0) * walkOp H (t 0) := by
  simp [altWalkProd]

/-- Left-peeling law for `altWalkProd`. -/
theorem altWalkProd_succ (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ t : Fin (p + 1) → ℝ) :
    altWalkProd H m θ t =
      phaseOp (ket m) (θ 0) * walkOp H (t 0) *
        altWalkProd H m (fun k ↦ θ k.succ) (fun k ↦ t k.succ) := by
  exact finProd_succ (fun k ↦ phaseOp (ket m) (θ k) * walkOp H (t k))

/-- `altWalkProd` on `Fin.cons`. -/
theorem altWalkProd_cons (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ₀ t₀ : ℝ) (θ t : Fin p → ℝ) :
    altWalkProd H m (Fin.cons θ₀ θ) (Fin.cons t₀ t) =
      phaseOp (ket m) θ₀ * walkOp H t₀ * altWalkProd H m θ t := by
  rw [altWalkProd_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- `altWalkProd` on `Fin.snoc`. -/
theorem altWalkProd_snoc (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ t : Fin p → ℝ) (θ_last t_last : ℝ) :
    altWalkProd H m (Fin.snoc (α := fun _ ↦ ℝ) θ θ_last) (Fin.snoc (α := fun _ ↦ ℝ) t t_last) =
      altWalkProd H m θ t * (phaseOp (ket m) θ_last * walkOp H t_last) := by
  have heq : (fun k : Fin (p + 1) ↦
      phaseOp (ket m) (Fin.snoc (α := fun _ ↦ ℝ) θ θ_last k) *
        walkOp H (Fin.snoc (α := fun _ ↦ ℝ) t t_last k)) =
      Fin.snoc (α := fun _ ↦ Matrix V V ℂ)
        (fun k : Fin p ↦ phaseOp (ket m) (θ k) * walkOp H (t k))
        (phaseOp (ket m) θ_last * walkOp H t_last) := by
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp
    · simp
  rw [altWalkProd, heq, finProd_snoc, altWalkProd]

/-- Concatenation law for `altWalkProd`. -/
theorem altWalkProd_append (H : Matrix V V ℂ) (m : V) {p q : ℕ}
    (θ₁ t₁ : Fin p → ℝ) (θ₂ t₂ : Fin q → ℝ) :
    altWalkProd H m (Fin.append θ₁ θ₂) (Fin.append t₁ t₂) =
      altWalkProd H m θ₁ t₁ * altWalkProd H m θ₂ t₂ := by
  rw [altWalkProd, altWalkProd, altWalkProd, ← finProd_append]
  congr 1
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Reversed alternating phase-walk product `∏_{k=1}^p exp(-iHt_k) exp(-iθ_k |m⟩⟨m|)`
(`main.tex:374, 434`). -/
noncomputable def altSearchProd (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ t : Fin p → ℝ) :
    Matrix V V ℂ :=
  finProd fun k ↦ walkOp H (t k) * phaseOp (ket m) (θ k)

/-- Zero-step `altSearchProd` equals the identity matrix. -/
@[simp]
theorem altSearchProd_zero (H : Matrix V V ℂ) (m : V) (θ t : Fin 0 → ℝ) :
    altSearchProd H m θ t = 1 := by
  simp [altSearchProd]

/-- One-step `altSearchProd`. -/
@[simp]
theorem altSearchProd_one (H : Matrix V V ℂ) (m : V) (θ t : Fin 1 → ℝ) :
    altSearchProd H m θ t = walkOp H (t 0) * phaseOp (ket m) (θ 0) := by
  simp [altSearchProd]

/-- Left-peeling law for `altSearchProd`. -/
theorem altSearchProd_succ (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ t : Fin (p + 1) → ℝ) :
    altSearchProd H m θ t =
      walkOp H (t 0) * phaseOp (ket m) (θ 0) *
        altSearchProd H m (fun k ↦ θ k.succ) (fun k ↦ t k.succ) := by
  exact finProd_succ (fun k ↦ walkOp H (t k) * phaseOp (ket m) (θ k))

/-- `altSearchProd` on `Fin.cons`. -/
theorem altSearchProd_cons (H : Matrix V V ℂ) (m : V) {p : ℕ} (θ₀ t₀ : ℝ) (θ t : Fin p → ℝ) :
    altSearchProd H m (Fin.cons θ₀ θ) (Fin.cons t₀ t) =
      walkOp H t₀ * phaseOp (ket m) θ₀ * altSearchProd H m θ t := by
  rw [altSearchProd_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- Concatenation law for `altSearchProd`. -/
theorem altSearchProd_append (H : Matrix V V ℂ) (m : V) {p q : ℕ}
    (θ₁ t₁ : Fin p → ℝ) (θ₂ t₂ : Fin q → ℝ) :
    altSearchProd H m (Fin.append θ₁ θ₂) (Fin.append t₁ t₂) =
      altSearchProd H m θ₁ t₁ * altSearchProd H m θ₂ t₂ := by
  rw [altSearchProd, altSearchProd, altSearchProd, ← finProd_append]
  congr 1
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- `altWalkProd` is unitary whenever `H` is Hermitian. -/
theorem altWalkProd_unitary {H : Matrix V V ℂ} (hH : H.IsHermitian) (m : V) {p : ℕ}
    (θ t : Fin p → ℝ) :
    altWalkProd H m θ t * (altWalkProd H m θ t)ᴴ = 1 ∧
      (altWalkProd H m θ t)ᴴ * altWalkProd H m θ t = 1 := by
  refine finProd_unitary (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [Matrix.conjTranspose_mul]
    calc phaseOp (ket m) (θ k) * walkOp H (t k) * ((walkOp H (t k))ᴴ * (phaseOp (ket m) (θ k))ᴴ)
        = phaseOp (ket m) (θ k) * (walkOp H (t k) * (walkOp H (t k))ᴴ) *
            (phaseOp (ket m) (θ k))ᴴ := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [walkOp_mul_conjTranspose hH, Matrix.mul_one,
            phaseOp_mul_conjTranspose (norm_ket m)]
  · rw [Matrix.conjTranspose_mul]
    calc (walkOp H (t k))ᴴ * (phaseOp (ket m) (θ k))ᴴ * (phaseOp (ket m) (θ k) * walkOp H (t k))
        = (walkOp H (t k))ᴴ * ((phaseOp (ket m) (θ k))ᴴ * phaseOp (ket m) (θ k)) *
            walkOp H (t k) := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [phaseOp_conjTranspose_mul (norm_ket m), Matrix.mul_one,
            walkOp_conjTranspose_mul hH]

/-- Time-reversal adjoint: `(altWalkProd H m θ t)ᴴ = altSearchProd H m (-θ ∘ rev) (-t ∘ rev)`. -/
theorem altWalkProd_conjTranspose_eq_altSearchProd {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (m : V) {p : ℕ} (θ t : Fin p → ℝ) :
    (altWalkProd H m θ t)ᴴ =
      altSearchProd H m (fun k ↦ -θ k.rev) (fun k ↦ -t k.rev) := by
  rw [altWalkProd, finProd_conjTranspose, altSearchProd]
  congr 1
  funext k
  rw [Matrix.conjTranspose_mul, walkOp_conjTranspose hH, phaseOp_conjTranspose]

/-- Reversal of state preparation (`main.tex:374`): if `|s⟩ = e^{-iγ} A |m⟩` with `A = altWalkProd`,
then `|m⟩ = e^{iγ} Aᴴ |s⟩` is an `altSearchProd` of the same query length `p`. -/
theorem altSearchProd_of_altWalkProd {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {m : V} {s : EuclideanSpace ℂ V} {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (h : s = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m)) :
    ket m = Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ)) •
      Matrix.toEuclideanLin
        (altSearchProd H m (fun k ↦ -θ k.rev) (fun k ↦ -t k.rev)) s := by
  rw [← altWalkProd_conjTranspose_eq_altSearchProd hH, h, map_smul, smul_smul,
    ← toEuclideanLin_mul_apply, (altWalkProd_unitary hH m θ t).2,
    toEuclideanLin_one_apply, ← Complex.exp_add]
  have h0 : -Complex.I * ((-γ : ℝ) : ℂ) + -Complex.I * (γ : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]

end Products

/-! ### 4. Integer Set GCD and Graph Vertex-Transitivity -/

section GcdAndSymmetry

/-- Greatest common divisor of all nonzero elements of a finite set of integers, defaulting to `1`
when no nonzero element exists (`main.tex:135`). -/
def setGcd (S : Finset ℤ) : ℕ :=
  if (S.filter (· ≠ 0)).Nonempty then (S.filter (· ≠ 0)).gcd Int.natAbs else 1

/-- Definitional formula for `setGcd`. -/
theorem setGcd_eq (S : Finset ℤ) :
    setGcd S = if (S.filter (· ≠ 0)).Nonempty then (S.filter (· ≠ 0)).gcd Int.natAbs else 1 := by
  rfl

/-- `setGcd S` is always strictly positive. -/
theorem setGcd_pos (S : Finset ℤ) : 0 < setGcd S := by
  unfold setGcd
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    have hx_ne : x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hnat_ne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx_ne
    exact Nat.pos_of_ne_zero fun h0 ↦ hnat_ne <|
      Nat.zero_dvd.mp (h0 ▸ Finset.gcd_dvd hx)
  · exact Nat.one_pos

/-- `(setGcd S : ℤ)` divides every element of `S`. -/
theorem setGcd_dvd {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) : (setGcd S : ℤ) ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0; exact dvd_zero _
  · have hmem : x ∈ S.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hx, hx0⟩
    have hne : (S.filter (· ≠ 0)).Nonempty := ⟨x, hmem⟩
    have hdvd : setGcd S ∣ x.natAbs := by
      simpa [setGcd, hne] using Finset.gcd_dvd hmem
    exact Int.natCast_dvd.mpr hdvd

/-- If `S` contains a nonzero element, then some element `x ∈ S` is not divisible by
`2 * setGcd S` (i.e. `x / setGcd S` is odd). -/
theorem exists_not_two_mul_setGcd_dvd {S : Finset ℤ} (hne : (S.filter (· ≠ 0)).Nonempty) :
    ∃ x ∈ S, ¬ ((2 * setGcd S : ℕ) : ℤ) ∣ x := by
  by_contra hall
  push Not at hall
  have hle : 2 * setGcd S ∣ setGcd S := by
    have hdef : setGcd S = (S.filter (· ≠ 0)).gcd Int.natAbs := by simp [setGcd, hne]
    rw [hdef]
    refine Finset.dvd_gcd fun x hx ↦ ?_
    rw [← hdef]
    exact Int.natCast_dvd.mp (hall x (Finset.mem_filter.mp hx).1)
  have hpos := setGcd_pos S
  have hle' := Nat.le_of_dvd hpos hle
  omega

/-- A simple graph `G` is **vertex-transitive** if its automorphism group acts transitively on its
vertex set (`main.tex:221`), reusing `PaperLib`'s `SimpleGraph.IsVertexTransitive`. -/
abbrev IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  SimpleGraph.IsVertexTransitive G

/-- Unpacking `SimpleGraph.IsVertexTransitive`: any two vertices are related by an automorphism. -/
theorem IsVertexTransitive.exists_iso {V : Type*} {G : SimpleGraph V}
    (hG : SimpleGraph.IsVertexTransitive G) (u v : V) : ∃ φ : G ≃g G, φ u = v :=
  hG u v

/-- Equivalence characterization of `SimpleGraph.IsVertexTransitive`. -/
theorem isVertexTransitive_iff {V : Type*} (G : SimpleGraph V) :
    SimpleGraph.IsVertexTransitive G ↔ ∀ u v : V, ∃ φ : G ≃g G, φ u = v :=
  SimpleGraph.isVertexTransitive_iff

/-- Graph isomorphisms preserve `SimpleGraph.IsVertexTransitive`. -/
theorem IsVertexTransitive.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : SimpleGraph.IsVertexTransitive G) : SimpleGraph.IsVertexTransitive H := by
  intro u v
  obtain ⟨φ, hφ⟩ := hG (e.symm u) (e.symm v)
  exact ⟨(e.symm.trans φ).trans e, by simp [hφ]⟩

/-- The permutation matrix reindexing a vector along an equivalence `e : V ≃ W`. -/
def permVec {V W : Type*} (e : V ≃ W) (v : EuclideanSpace ℂ V) : EuclideanSpace ℂ W :=
  WithLp.toLp 2 (fun w ↦ v.ofLp (e.symm w))

@[simp]
theorem permVec_apply {V W : Type*} (e : V ≃ W) (v : EuclideanSpace ℂ V) (w : W) :
    (permVec e v).ofLp w = v.ofLp (e.symm w) := by rfl

/-- Permutation reindexing maps `|m⟩` to `|e m⟩`. -/
theorem permVec_ket {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W) (m : V) :
    permVec e (ket m) = ket (e m) := by
  ext w
  simp [permVec_apply, ket_apply, e.symm_apply_eq]

/-- Permutation reindexing maps the uniform state on `V` to the uniform state on `W`. -/
theorem permVec_uniformState {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) :
    permVec e (uniformState V) = uniformState W := by
  ext w
  simp [permVec_apply, uniformState_apply, Fintype.card_congr e]

/-- Graph isomorphism equivariance of the Laplacian matrix over `ℂ`. -/
theorem iso_lapMatrix_complex_apply {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u v : V) :
    H.lapMatrix ℂ (e u) (e v) = G.lapMatrix ℂ u v := by
  have hdeg : H.degree (e u) = G.degree u := by
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun w hw ↦ ⟨e w, ?_, e.symm_apply_apply w⟩)
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      simpa using e.symm.map_adj_iff.mpr hw
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact e.map_adj_iff.mpr hw
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, e.injective.eq_iff, e.map_adj_iff, hdeg]

/-- Graph isomorphism equivariance of the Laplacian quantum walk `exp(-iLt)`. -/
theorem walkOp_lapMatrix_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (t : ℝ) (u v : V) :
    walkOp (H.lapMatrix ℂ) t (e u) (e v) = walkOp (G.lapMatrix ℂ) t u v := by
  let φ : Matrix V V ℂ ≃ₐ[ℚ] Matrix W W ℂ := Matrix.reindexAlgEquiv ℚ ℂ e.toEquiv
  have hφ_cont : Continuous φ := by
    change Continuous fun M : Matrix V V ℂ ↦ Matrix.of fun y₁ y₂ ↦ M (e.symm y₁) (e.symm y₂)
    fun_prop
  have hφs_cont : Continuous φ.symm := by
    change Continuous fun M : Matrix W W ℂ ↦ Matrix.of fun x₁ x₂ ↦ M (e x₁) (e x₂)
    fun_prop
  have hφ_lap : φ ((-Complex.I * (t : ℂ)) • G.lapMatrix ℂ) =
      (-Complex.I * (t : ℂ)) • H.lapMatrix ℂ := by
    ext y₁ y₂
    have h := iso_lapMatrix_complex_apply e (e.symm y₁) (e.symm y₂)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    simp only [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact congrArg ((-Complex.I * (t : ℂ)) * ·) h.symm
  have htsum : φ (∑' k : ℕ, (k.factorial : ℚ)⁻¹ • ((-Complex.I * (t : ℂ)) • G.lapMatrix ℂ) ^ k) =
      ∑' k : ℕ, φ ((k.factorial : ℚ)⁻¹ • ((-Complex.I * (t : ℂ)) • G.lapMatrix ℂ) ^ k) :=
    Function.LeftInverse.map_tsum _ hφ_cont hφs_cont φ.left_inv
  have hmat : φ (walkOp (G.lapMatrix ℂ) t) = walkOp (H.lapMatrix ℂ) t := by
    rw [walkOp, walkOp, NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
    refine htsum.trans (tsum_congr fun k ↦ ?_)
    rw [map_smul, map_pow, hφ_lap]
  have hentry := congrArg (fun M : Matrix W W ℂ ↦ M (e u) (e v)) hmat.symm
  simp only [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply] at hentry
  change walkOp (H.lapMatrix ℂ) t (e u) (e v) =
    walkOp (G.lapMatrix ℂ) t (e.symm (e u)) (e.symm (e v)) at hentry
  rwa [e.symm_apply_apply, e.symm_apply_apply] at hentry

/-- Action of `walkOp (H.lapMatrix ℂ) t` intertwines `permVec e`. -/
theorem toEuclideanLin_walkOp_lapMatrix_permVec {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (t : ℝ) (v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (walkOp (H.lapMatrix ℂ) t) (permVec e.toEquiv v) =
      permVec e.toEquiv (Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) v) := by
  ext w
  rw [toEuclideanLin_apply_ofLp, permVec_apply, toEuclideanLin_apply_ofLp,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  rw [← e.toEquiv.sum_comp
    (fun y : W ↦ walkOp (H.lapMatrix ℂ) t w y * (permVec e.toEquiv v).ofLp y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [permVec_apply, e.toEquiv.symm_apply_apply]
  have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
  have hx : e.toEquiv x = e x := rfl
  conv_lhs => rw [hx, hw, walkOp_lapMatrix_iso e t (e.symm w) x]
  rfl

/-- Action of `phaseOp (ket (e m)) θ` intertwines `permVec e`. -/
theorem toEuclideanLin_phaseOp_ket_permVec {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (m : V) (θ : ℝ) (v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (phaseOp (ket (e m)) θ) (permVec e v) =
      permVec e (Matrix.toEuclideanLin (phaseOp (ket m) θ) v) := by
  ext w
  simp only [toEuclideanLin_phaseOp, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, permVec_apply, ket_apply, e.symm_apply_eq]
  have hinner : ⟪ket (e m), permVec e v⟫_ℂ = ⟪ket m, v⟫_ℂ := by
    simp [PiLp.inner_apply, ket_apply, permVec_apply]
  rw [hinner]

/-- Equivariance of `altWalkProd` under graph isomorphisms: if `(p, γ, θ, t)` prepares `|s⟩` from
`|m⟩` on `G`, then the exact same parameters prepare `|s⟩` from `|e m⟩` on `H`. -/
theorem altWalkProd_lapMatrix_permVec {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (m : V) {p : ℕ}
    (θ t : Fin p → ℝ) (v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (altWalkProd (H.lapMatrix ℂ) (e m) θ t) (permVec e.toEquiv v) =
      permVec e.toEquiv (Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m θ t) v) := by
  have hlist : ∀ L : List (Fin p),
      Matrix.toEuclideanLin
          (L.map fun k ↦ phaseOp (ket (e m)) (θ k) * walkOp (H.lapMatrix ℂ) (t k)).prod
          (permVec e.toEquiv v) =
        permVec e.toEquiv (Matrix.toEuclideanLin
          (L.map fun k ↦ phaseOp (ket m) (θ k) * walkOp (G.lapMatrix ℂ) (t k)).prod v) := by
    intro L
    induction L with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons, toEuclideanLin_mul_apply, ih]
      rw [toEuclideanLin_walkOp_lapMatrix_permVec e]
      exact toEuclideanLin_phaseOp_ket_permVec e.toEquiv m (θ k) _
  exact hlist (List.finRange p)

end GcdAndSymmetry

end Papers.arxiv_2307_16133
