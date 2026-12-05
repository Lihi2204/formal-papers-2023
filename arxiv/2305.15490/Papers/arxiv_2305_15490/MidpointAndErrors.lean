module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Hongliang Mu, Patrick
   Buchfink, Rudy Geelen, Silke Glas, Boris Kramer, "Symplectic model reduction of Hamiltonian
   systems using data-driven quadratic manifolds", arXiv:2305.15490 (arXiv:2305.15490v2),
   https://arxiv.org/abs/2305.15490. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15490.Defs
public import Papers.arxiv_2305_15490.QuadraticCotangentLift
public import Papers.arxiv_2305_15490.BlockwiseQuadratic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Implicit Midpoint Time Integration and Model-Reduction Error Measures

This module formalizes the numerical time-integration properties and model-reduction error metrics
from Section 4.1 of Sharma, Mu, Buchfink, Geelen, Glas, and Kramer (`arXiv:2305.15490`,
`arXiv:2305.15490v2`), verified under standard Lean axioms:

1. **Implicit midpoint rule**: exact conservation of symmetric quadratic invariants (and in
   particular `sepQuadHamiltonian`), equivalence with the linear Cayley transition operator,
   symplecticity of `implicitMidpointCayley`, unconditional invertibility and symplecticity for
   positive-semidefinite Hessians, the entrywise cubic map `entrywiseCube` and quartic potential
   `quarticPotential`, and an explicit quartic Hamiltonian step demonstrating non-conservation of
   higher-order invariants.
2. **Model-reduction error measures**: columnwise lifting `mapCols`, average relative squared
   Frobenius projection error `avgRelProjError`, average relative squared Frobenius state error
   `avgRelStateError`, and linear and nonlinear Hamiltonian energy errors `hamErrorLin` and
   `hamErrorNonlin`, together with nonnegativity, exact-reconstruction vanishing, exact vanishing
   of `hamErrorLin` along canonical ROM and SMG-QMCL-ROM trajectories, and equality of
   `avgRelProjError` in `q` when QMCL and BQ share the same quadratic position approximation.

## Main declarations

- `Papers.«arxiv-2305.15490».IsImplicitMidpointStep`,
  `Papers.«arxiv-2305.15490».implicitMidpoint_conserves_quadHamiltonian`,
  `Papers.«arxiv-2305.15490».implicitMidpoint_conserves_sepQuadHamiltonian`,
  `Papers.«arxiv-2305.15490».implicitMidpointCayley`,
  `Papers.«arxiv-2305.15490».isImplicitMidpointStep_linear_iff_cayley`,
  `Papers.«arxiv-2305.15490».isSymplecticMatrix_implicitMidpoint_cayley`,
  `Papers.«arxiv-2305.15490».isUnit_one_sub_smul_canonicalJ_mul_of_posSemidef`,
  `Papers.«arxiv-2305.15490».isSymplecticMatrix_implicitMidpoint_cayley_of_posSemidef`
- `Papers.«arxiv-2305.15490».entrywiseCube`, `Papers.«arxiv-2305.15490».quarticPotential`,
  `Papers.«arxiv-2305.15490».hasGradientAt_quarticPotential`,
  `Papers.«arxiv-2305.15490».quarticOscillatorHamiltonian`,
  `Papers.«arxiv-2305.15490».exists_implicitMidpoint_not_conserving_quartic`
- `Papers.«arxiv-2305.15490».mapCols`, `Papers.«arxiv-2305.15490».avgRelProjError`,
  `Papers.«arxiv-2305.15490».avgRelStateError`, `Papers.«arxiv-2305.15490».hamErrorLin`,
  `Papers.«arxiv-2305.15490».hamErrorNonlin`,
  `Papers.«arxiv-2305.15490».hamErrorLin_eq_zero_of_canonical_rom`,
  `Papers.«arxiv-2305.15490».hamErrorLin_qmclMap_eq_zero`,
  `Papers.«arxiv-2305.15490».avgRelProjError_qmclPos_eq_bqPos`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`):
  - Section 4.1 (`\label{sec:err_measures}`, lines 987–1020), `\label{eq:err_rel_proj_train}`,
    `\label{eq:err_rel_sim_train}`, `\label{eq:err_hamiltonian}`,
    `\label{eq:err_hamiltonian_non}`: `IsImplicitMidpointStep`,
    `implicitMidpoint_conserves_quadHamiltonian`,
    `implicitMidpoint_conserves_sepQuadHamiltonian`, `implicitMidpointCayley`,
    `isImplicitMidpointStep_linear_iff_cayley`, `isSymplecticMatrix_implicitMidpoint_cayley`,
    `isUnit_one_sub_smul_canonicalJ_mul_of_posSemidef`,
    `exists_implicitMidpoint_not_conserving_quartic`, `mapCols`, `avgRelProjError`,
    `avgRelStateError`, `hamErrorLin`, `hamErrorNonlin`, `hamErrorNonlin_eq_hamErrorLin`,
    `hamErrorLin_eq_zero_of_canonical_rom`, `hamErrorLin_qmclMap_eq_zero`.
  - Sections 4.1, 4.2, and 4.3 (lines 993, 1177, 1496, shared quadratic position projection error
    between QMCL and BQ): `avgRelProjError_qmclPos_eq_bqPos`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix

/-! ### 1. Implicit midpoint integrator: quadratic conservation, symplecticity, and quartic drift -/

section ImplicitMidpoint

/-- One step of the implicit midpoint time-integration scheme `(y₁ - y₀) / dt = f((y₀ + y₁) / 2)`,
written in division-free form `y₁ - y₀ = dt • f((1 / 2) • (y₀ + y₁))`. -/
def IsImplicitMidpointStep {ι : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (dt : ℝ)
    (y₀ y₁ : EuclideanSpace ℝ ι) : Prop :=
  y₁ - y₀ = dt • f ((1 / 2 : ℝ) • (y₀ + y₁))

/-- Definitional unfolding of `IsImplicitMidpointStep`. -/
theorem isImplicitMidpointStep_def {ι : Type*}
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (dt : ℝ)
    (y₀ y₁ : EuclideanSpace ℝ ι) :
    IsImplicitMidpointStep f dt y₀ y₁ =
      (y₁ - y₀ = dt • f ((1 / 2 : ℝ) • (y₀ + y₁))) := rfl

@[simp, grind =]
theorem isImplicitMidpointStep_iff {ι : Type*}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {dt : ℝ}
    {y₀ y₁ : EuclideanSpace ℝ ι} :
    IsImplicitMidpointStep f dt y₀ y₁ ↔
      y₁ - y₀ = dt • f ((1 / 2 : ℝ) • (y₀ + y₁)) := Iff.rfl

/-- Exact conservation of any symmetric quadratic Hamiltonian `½ ⟪y, M y⟫` across a single implicit
midpoint step of the linear canonical Hamiltonian vector field `y ↦ J_{2n} M y`. -/
theorem implicitMidpoint_conserves_quadHamiltonian {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm)
    {dt : ℝ} {y₀ y₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hStep : IsImplicitMidpointStep (matCLM (canonicalJ n * M)) dt y₀ y₁) :
    (1 / 2 : ℝ) * ⟪y₁, matCLM M y₁⟫_ℝ = (1 / 2 : ℝ) * ⟪y₀, matCLM M y₀⟫_ℝ := by
  let m : EuclideanSpace ℝ (Fin n ⊕ Fin n) := (1 / 2 : ℝ) • (y₀ + y₁)
  have hSym : ⟪y₀, matCLM M y₁⟫_ℝ = ⟪y₁, matCLM M y₀⟫_ℝ := by
    rw [inner_matCLM_right, show Mᵀ = M from hM, real_inner_comm]
  have hDiff : ⟪y₁, matCLM M y₁⟫_ℝ - ⟪y₀, matCLM M y₀⟫_ℝ =
      ⟪y₁ - y₀, matCLM M (y₀ + y₁)⟫_ℝ := by
    rw [map_add, inner_sub_left, inner_add_right, inner_add_right, hSym]
    ring
  have hm2 : y₀ + y₁ = (2 : ℝ) • m := by
    dsimp [m]
    rw [smul_smul]
    norm_num
  have hStep' : y₁ - y₀ = dt • matCLM (canonicalJ n) (matCLM M m) := by
    rw [isImplicitMidpointStep_iff.mp hStep, matCLM_mul_apply]
  have hAdd : matCLM M (y₀ + y₁) = (2 : ℝ) • matCLM M m := by
    rw [hm2, map_smul]
  have hSkew : ⟪y₁ - y₀, matCLM M (y₀ + y₁)⟫_ℝ = 0 := by
    rw [hStep', hAdd, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      inner_matCLM_self_eq_zero_of_skewSymm (canonicalJ_transpose n) (matCLM M m)]
    ring
  linarith

private lemma sepQuadHamiltonian_eq_half_block_quad {n : ℕ}
    (Hq Hp : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    sepQuadHamiltonian Hq Hp y =
      (1 / 2 : ℝ) * ⟪y, matCLM (Matrix.fromBlocks Hq 0 0 Hp) y⟫_ℝ := by
  conv_lhs => rw [← pairQP_fstQ_sndP y]
  conv_rhs => rw [← pairQP_fstQ_sndP y]
  rw [sepQuadHamiltonian_pairQP, matCLM_fromBlocks_pairQP]
  simp only [matCLM_zero, zero_apply, add_zero, zero_add, inner_pairQP]
  ring

/-- Exact conservation of `sepQuadHamiltonian Hq Hp` across any implicit midpoint step for
symmetric `Hq` and `Hp`. -/
theorem implicitMidpoint_conserves_sepQuadHamiltonian {n : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    {dt : ℝ} {y₀ y₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hStep : IsImplicitMidpointStep (canonicalHamVec (sepQuadHamiltonian Hq Hp)) dt y₀ y₁) :
    sepQuadHamiltonian Hq Hp y₁ = sepQuadHamiltonian Hq Hp y₀ := by
  have hBlockSymm : (Matrix.fromBlocks Hq 0 0 Hp).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hHq.eq, hHp.eq, transpose_zero]
  have hVec : canonicalHamVec (sepQuadHamiltonian Hq Hp) =
      ⇑(matCLM (canonicalJ n * Matrix.fromBlocks Hq 0 0 Hp)) := by
    funext y
    rw [← pairQP_fstQ_sndP y, canonicalHamVec_sepQuadHamiltonian hHq hHp]
  rw [hVec] at hStep
  rw [sepQuadHamiltonian_eq_half_block_quad, sepQuadHamiltonian_eq_half_block_quad]
  exact implicitMidpoint_conserves_quadHamiltonian hBlockSymm hStep

/-- Cayley transition matrix `(I - (dt / 2) J_{2n} M)⁻¹ (I + (dt / 2) J_{2n} M)` of one linear
implicit midpoint step for a quadratic Hamiltonian with Hessian `M`. -/
noncomputable def implicitMidpointCayley {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (dt : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (1 - (dt / 2) • (canonicalJ n * M))⁻¹ * (1 + (dt / 2) • (canonicalJ n * M))

/-- Definitional unfolding of `implicitMidpointCayley`. -/
theorem implicitMidpointCayley_def {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (dt : ℝ) :
    implicitMidpointCayley M dt =
      (1 - (dt / 2) • (canonicalJ n * M))⁻¹ * (1 + (dt / 2) • (canonicalJ n * M)) := rfl

/-- When `I - (dt / 2) J_{2n} M` is invertible, `y₁` solves the linear implicit midpoint step from
`y₀` if and only if `y₁ = matCLM (implicitMidpointCayley M dt) y₀`. -/
theorem isImplicitMidpointStep_linear_iff_cayley {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {dt : ℝ}
    (hUnit : IsUnit (1 - (dt / 2 : ℝ) • (canonicalJ n * M)))
    (y₀ y₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsImplicitMidpointStep (matCLM (canonicalJ n * M)) dt y₀ y₁ ↔
      y₁ = matCLM (implicitMidpointCayley M dt) y₀ := by
  let A := canonicalJ n * M
  let Bm := 1 - (dt / 2 : ℝ) • A
  let Bp := 1 + (dt / 2 : ℝ) • A
  have hDet : IsUnit Bm.det := (isUnit_iff_isUnit_det Bm).mp hUnit
  have hLin : IsImplicitMidpointStep (matCLM A) dt y₀ y₁ ↔ matCLM Bm y₁ = matCLM Bp y₀ := by
    rw [isImplicitMidpointStep_iff]
    have hRhs : dt • matCLM A ((1 / 2 : ℝ) • (y₀ + y₁)) =
        (dt / 2 : ℝ) • matCLM A y₀ + (dt / 2 : ℝ) • matCLM A y₁ := by
      rw [map_smul, smul_smul, show dt * (1 / 2 : ℝ) = dt / 2 by ring, map_add, smul_add]
    have hBm : matCLM Bm y₁ = y₁ - (dt / 2 : ℝ) • matCLM A y₁ := by
      simp [Bm, matCLM_sub, matCLM_smul]
    have hBp : matCLM Bp y₀ = y₀ + (dt / 2 : ℝ) • matCLM A y₀ := by
      simp [Bp, matCLM_add, matCLM_smul]
    rw [hRhs, hBm, hBp, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    exact ⟨fun h ↦ h.trans (by abel), fun h ↦ h.trans (by abel)⟩
  rw [hLin, implicitMidpointCayley_def]
  change matCLM Bm y₁ = matCLM Bp y₀ ↔ y₁ = matCLM (Bm⁻¹ * Bp) y₀
  constructor
  · intro h
    have hInv := congrArg (matCLM Bm⁻¹) h
    rwa [← matCLM_mul_apply, nonsing_inv_mul Bm hDet, matCLM_one, ContinuousLinearMap.id_apply,
      ← matCLM_mul_apply] at hInv
  · intro h
    rw [h, ← matCLM_mul_apply, ← Matrix.mul_assoc, mul_nonsing_inv Bm hDet, Matrix.one_mul]

/-- Symplecticity of the implicit midpoint Cayley transition matrix
`C = (I - (dt / 2) J_{2n} M)⁻¹ (I + (dt / 2) J_{2n} M)` for any symmetric Hessian `M` and step
size `dt` such that `I - (dt / 2) J_{2n} M` is invertible. -/
theorem isSymplecticMatrix_implicitMidpoint_cayley {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm) {dt : ℝ}
    (hUnit : IsUnit (1 - (dt / 2 : ℝ) • (canonicalJ n * M))) :
    IsSymplecticMatrix (implicitMidpointCayley M dt) := by
  let c : ℝ := dt / 2
  let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := canonicalJ n * M
  let Bm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := 1 - c • A
  let Bp : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := 1 + c • A
  have hDet : IsUnit Bm.det := (isUnit_iff_isUnit_det Bm).mp hUnit
  have hDetT : IsUnit Bmᵀ.det := by rwa [det_transpose]
  have hComm : Bm * Bp = Bp * Bm := by
    dsimp [Bm, Bp]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm]
    module
  have hInvComm : Bm⁻¹ * Bp = Bp * Bm⁻¹ := by
    calc
      Bm⁻¹ * Bp = Bm⁻¹ * (Bp * (Bm * Bm⁻¹)) := by
        rw [mul_nonsing_inv Bm hDet, Matrix.mul_one]
      _ = Bm⁻¹ * ((Bp * Bm) * Bm⁻¹) := by rw [Matrix.mul_assoc Bp Bm Bm⁻¹]
      _ = (Bm⁻¹ * Bm) * (Bp * Bm⁻¹) := by
        rw [← hComm]
        simp only [Matrix.mul_assoc]
      _ = Bp * Bm⁻¹ := by rw [nonsing_inv_mul Bm hDet, Matrix.one_mul]
  have hAJ : Aᵀ * canonicalJ n + canonicalJ n * A = 0 := by
    dsimp [A]
    rw [transpose_mul, hM.eq, Matrix.mul_assoc M, transpose_canonicalJ_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc (canonicalJ n), canonicalJ_mul_self, neg_one_mul, add_neg_cancel]
  have hQuadEq : Bpᵀ * canonicalJ n * Bp = Bmᵀ * canonicalJ n * Bm := by
    have hDiff : Bpᵀ * canonicalJ n * Bp - Bmᵀ * canonicalJ n * Bm =
        (2 * c) • (Aᵀ * canonicalJ n + canonicalJ n * A) := by
      dsimp [Bp, Bm]
      simp only [transpose_add, transpose_sub, transpose_one, transpose_smul, add_mul, sub_mul,
        mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      module
    rw [hAJ, smul_zero] at hDiff
    exact sub_eq_zero.mp hDiff
  rw [isSymplecticMatrix_iff, implicitMidpointCayley_def]
  change (Bm⁻¹ * Bp)ᵀ * canonicalJ n * (Bm⁻¹ * Bp) = canonicalJ n
  rw [hInvComm, transpose_mul, transpose_nonsing_inv]
  calc
    Bmᵀ⁻¹ * Bpᵀ * canonicalJ n * (Bp * Bm⁻¹)
      = Bmᵀ⁻¹ * (Bpᵀ * canonicalJ n * Bp) * Bm⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Bmᵀ⁻¹ * (Bmᵀ * canonicalJ n * Bm) * Bm⁻¹ := by rw [hQuadEq]
    _ = canonicalJ n := by
        rw [← Matrix.mul_assoc Bmᵀ⁻¹, ← Matrix.mul_assoc Bmᵀ⁻¹, nonsing_inv_mul Bmᵀ hDetT,
          Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv Bm hDet, Matrix.mul_one]

/-- Unconditional invertibility of `I - c J_{2n} M` for every step-size factor `c : ℝ` whenever
the quadratic Hamiltonian Hessian `M` is symmetric positive semidefinite. -/
theorem isUnit_one_sub_smul_canonicalJ_mul_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef) (c : ℝ) :
    IsUnit (1 - c • (canonicalJ n * M)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  let v := u - w
  have hv : (1 - c • (canonicalJ n * M)) *ᵥ v = 0 := by
    dsimp [v]
    rw [mulVec_sub, huw, sub_self]
  have hvEq : v = c • (canonicalJ n *ᵥ (M *ᵥ v)) := by
    have h0 : v - c • (canonicalJ n *ᵥ (M *ᵥ v)) = 0 := by
      simpa only [sub_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec] using hv
    exact sub_eq_zero.mp h0
  have hSkew : dotProduct (M *ᵥ v) (canonicalJ n *ᵥ (M *ᵥ v)) = 0 := by
    have h := inner_matCLM_self_eq_zero_of_skewSymm (canonicalJ_transpose n)
      (WithLp.toLp 2 (M *ᵥ v))
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matCLM_apply, dotProduct,
      mul_comm] using h
  have hDotZero : star v ⬝ᵥ (M *ᵥ v) = 0 := by
    rw [star_trivial]
    conv_lhs => arg 1; rw [hvEq]
    rw [smul_dotProduct, dotProduct_comm, hSkew, smul_zero]
  have hMv : M *ᵥ v = 0 := hM.dotProduct_mulVec_zero_iff.mp hDotZero
  have hvZero : v = 0 := by
    rw [hvEq, hMv, mulVec_zero, smul_zero]
  exact sub_eq_zero.mp hvZero

/-- Unconditional symplecticity of `implicitMidpointCayley M dt` for every step size `dt : ℝ` when
`M` is symmetric positive semidefinite. -/
theorem isSymplecticMatrix_implicitMidpoint_cayley_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef) (dt : ℝ) :
    IsSymplecticMatrix (implicitMidpointCayley M dt) :=
  isSymplecticMatrix_implicitMidpoint_cayley hM.isHermitian.isSymm
    (isUnit_one_sub_smul_canonicalJ_mul_of_posSemidef hM (dt / 2))

private noncomputable def coordCLM {m : ℕ} (k : Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin m ↦ ℝ) k

/-- Entrywise cubic vector `(q_0³, …, q_{m-1}³)` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def entrywiseCube {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ q.ofLp k ^ 3

/-- Definitional unfolding of `entrywiseCube`. -/
theorem entrywiseCube_def {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    entrywiseCube q = WithLp.toLp 2 fun k ↦ q.ofLp k ^ 3 := rfl

@[simp, grind =]
theorem entrywiseCube_ofLp {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (entrywiseCube q).ofLp k = q.ofLp k ^ 3 := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `entrywiseCube`. -/
theorem contDiff_entrywiseCube (m : ℕ) :
    ContDiff ℝ ⊤ (entrywiseCube (m := m)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have hEq : (entrywiseCube (m := m)) = fun q ↦ e (fun k ↦ (coordCLM k q) ^ 3) := rfl
  rw [hEq]
  exact e.contDiff.comp (contDiff_pi.mpr fun k ↦ (coordCLM k).contDiff.pow 3)

/-- Quartic potential `(1 / 4) ∑_k q_k⁴` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def quarticPotential {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin m, q.ofLp k ^ 4

/-- Definitional unfolding of `quarticPotential`. -/
theorem quarticPotential_def {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    quarticPotential q = (1 / 4 : ℝ) * ∑ k : Fin m, q.ofLp k ^ 4 := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `quarticPotential`. -/
theorem contDiff_quarticPotential (m : ℕ) :
    ContDiff ℝ ⊤ (quarticPotential (m := m)) := by
  have hEq : (quarticPotential (m := m)) =
      fun q ↦ (1 / 4 : ℝ) * ∑ k : Fin m, (coordCLM k q) ^ 4 := rfl
  rw [hEq]
  exact contDiff_const.mul (ContDiff.sum fun k _ ↦ (coordCLM k).contDiff.pow 4)

/-- Exact Euclidean gradient `∇ (quarticPotential) q = entrywiseCube q`. -/
theorem hasGradientAt_quarticPotential {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt quarticPotential (entrywiseCube q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hSum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ k : Fin m, (coordCLM k z) ^ 4)
      (∑ k : Fin m, (4 • (coordCLM k q) ^ 3) • coordCLM k) q := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    simpa only [Nat.add_sub_cancel] using ((coordCLM k).hasFDerivAt (x := q)).pow 4
  have hScale : HasFDerivAt quarticPotential _ q := hSum.const_smul (c := (1 / 4 : ℝ))
  refine hScale.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    entrywiseCube_ofLp, coordCLM, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Gradient formula `gradient quarticPotential q = entrywiseCube q`. -/
@[simp]
theorem gradient_quarticPotential {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    gradient quarticPotential q = entrywiseCube q :=
  (hasGradientAt_quarticPotential q).gradient

/-- Canonical one-degree-of-freedom quartic Hamiltonian `H(q, p) = ½ p² + ¼ q⁴`. -/
noncomputable def quarticOscillatorHamiltonian
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  sepQuadHamiltonian 0 1 y + quarticPotential (fstQ 1 y)

/-- Definitional unfolding of `quarticOscillatorHamiltonian`. -/
theorem quarticOscillatorHamiltonian_def
    (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    quarticOscillatorHamiltonian y =
      sepQuadHamiltonian 0 1 y + quarticPotential (fstQ 1 y) := rfl

/-- Canonical Hamiltonian vector field `(p, -q³)` of `quarticOscillatorHamiltonian`. -/
theorem canonicalHamVec_quarticOscillatorHamiltonian
    (q p : EuclideanSpace ℝ (Fin 1)) :
    canonicalHamVec quarticOscillatorHamiltonian (pairQP q p) =
      pairQP p (-entrywiseCube q) := by
  let y := pairQP q p
  have hQuad : HasGradientAt (sepQuadHamiltonian (0 : Matrix (Fin 1) (Fin 1) ℝ) 1)
      (matCLM (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1) y) y := by
    rw [← gradient_sepQuadHamiltonian Matrix.isSymm_zero Matrix.isSymm_one y]
    exact ((contDiff_sepQuadHamiltonian 0 1).differentiable (by simp) y).hasGradientAt
  have hQuart : HasGradientAt (fun z ↦ quarticPotential (fstQ 1 z))
      (pairQP (entrywiseCube q) 0) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hComp := (hasGradientAt_quarticPotential (fstQ 1 y)).hasFDerivAt.comp y
      (fstQ 1).hasFDerivAt
    refine hComp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, y, fstQ_pairQP]
    conv_rhs => rw [← pairQP_fstQ_sndP v]
    rw [inner_pairQP, inner_zero_left, add_zero]
  have hAdd : HasGradientAt quarticOscillatorHamiltonian
      (matCLM (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1) y +
        pairQP (entrywiseCube q) 0) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hQuad.hasFDerivAt.add hQuart.hasFDerivAt
  have hGrad : gradient quarticOscillatorHamiltonian y = pairQP (entrywiseCube q) p := by
    have hTot := hAdd.gradient
    have hBlock : matCLM (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1) y =
        pairQP 0 p := by
      dsimp [y]
      rw [matCLM_fromBlocks_pairQP]
      simp
    rw [hBlock, ← pairQP_add, zero_add, add_zero] at hTot
    exact hTot
  rw [canonicalHamVec_def, show pairQP q p = y from rfl, hGrad, matCLM_canonicalJ_pairQP]

/-- Explicit witness that the implicit midpoint rule does not conserve quartic Hamiltonians in
general: for `H(q, p) = ½ p² + ¼ q⁴` with step size `dt = 2`, the step from `(0, 2)` to `(2, 0)`
has midpoint `(1, 1)` and satisfies the implicit midpoint equation exactly, yet increases the
Hamiltonian from `2` to `4`. -/
theorem exists_implicitMidpoint_not_conserving_quartic :
    ∃ (dt : ℝ) (y₀ y₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      0 < dt ∧
      IsImplicitMidpointStep (canonicalHamVec quarticOscillatorHamiltonian) dt y₀ y₁ ∧
      quarticOscillatorHamiltonian y₁ ≠ quarticOscillatorHamiltonian y₀ := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let e2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
  refine ⟨2, pairQP 0 e2, pairQP e2 0, by norm_num, ?_, ?_⟩
  · rw [isImplicitMidpointStep_iff]
    have hMid : (1 / 2 : ℝ) • (pairQP 0 e2 + pairQP e2 0) = pairQP e1 e1 := by
      rw [← pairQP_add, ← pairQP_smul]
      congr 1
      · ext i; simp [e1, e2]
      · ext i; simp [e1, e2]
    rw [hMid, canonicalHamVec_quarticOscillatorHamiltonian, ← pairQP_sub, ← pairQP_smul]
    congr 1
    · ext i; simp [e1, e2]
    · ext i; simp [e1, e2, entrywiseCube_def]
  · have h0 : quarticOscillatorHamiltonian (pairQP 0 e2) = 2 := by
      rw [quarticOscillatorHamiltonian_def, sepQuadHamiltonian_pairQP, fstQ_pairQP,
        quarticPotential_def, matCLM_zero, zero_apply, inner_zero_right, matCLM_one,
        ContinuousLinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.zero_apply, e2]
      norm_num
    have h1 : quarticOscillatorHamiltonian (pairQP e2 0) = 4 := by
      rw [quarticOscillatorHamiltonian_def, sepQuadHamiltonian_pairQP, fstQ_pairQP,
        quarticPotential_def, matCLM_zero, zero_apply, inner_zero_right, matCLM_one,
        ContinuousLinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.zero_apply, e2]
      norm_num
    rw [h1, h0]
    norm_num

end ImplicitMidpoint

/-! ### 2. Projection, state-reconstruction, and Hamiltonian error measures -/

section ErrorMeasures

open scoped Matrix.Norms.Frobenius

/-- Column-by-column application of a vector mapping `Γ` to a snapshot matrix `A`. -/
def mapCols {ι κ σ : Type*} (Γ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (A : Matrix ι σ ℝ) : Matrix κ σ ℝ :=
  Matrix.of fun i k ↦ (Γ (WithLp.toLp 2 fun j ↦ A j k)).ofLp i

/-- Definitional unfolding of `mapCols`. -/
theorem mapCols_def {ι κ σ : Type*} (Γ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (A : Matrix ι σ ℝ) :
    mapCols Γ A = Matrix.of fun i k ↦ (Γ (WithLp.toLp 2 fun j ↦ A j k)).ofLp i := rfl

@[simp, grind =]
theorem mapCols_apply {ι κ σ : Type*} (Γ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (A : Matrix ι σ ℝ) (i : κ) (k : σ) :
    mapCols Γ A i k = (Γ (WithLp.toLp 2 fun j ↦ A j k)).ofLp i := rfl

@[simp]
theorem mapCols_matCLM {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (W : Matrix κ ι ℝ) (A : Matrix ι σ ℝ) :
    mapCols (matCLM W) A = W * A := by
  ext i k
  simp [mapCols_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Average relative squared Frobenius projection error across `M` parameter snapshot matrices. -/
noncomputable def avgRelProjError {M n r ns : ℕ}
    (Γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin M → Matrix (Fin n) (Fin ns) ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, ‖Q i - mapCols Γq (Vᵀ * Q i)‖ ^ 2 / ‖Q i‖ ^ 2

/-- Definitional unfolding of `avgRelProjError`. -/
theorem avgRelProjError_def {M n r ns : ℕ}
    (Γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin M → Matrix (Fin n) (Fin ns) ℝ) :
    avgRelProjError Γq V Q =
      (1 / (M : ℝ)) * ∑ i : Fin M, ‖Q i - mapCols Γq (Vᵀ * Q i)‖ ^ 2 / ‖Q i‖ ^ 2 := rfl

/-- Average relative squared Frobenius state-reconstruction error across `M` trajectories. -/
noncomputable def avgRelStateError {M n r ns : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (Y : Fin M → Matrix (Fin n ⊕ Fin n) (Fin ns) ℝ)
    (YRed : Fin M → Matrix (Fin r ⊕ Fin r) (Fin ns) ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, ‖Y j - mapCols Γ (YRed j)‖ ^ 2 / ‖Y j‖ ^ 2

/-- Definitional unfolding of `avgRelStateError`. -/
theorem avgRelStateError_def {M n r ns : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (Y : Fin M → Matrix (Fin n ⊕ Fin n) (Fin ns) ℝ)
    (YRed : Fin M → Matrix (Fin r ⊕ Fin r) (Fin ns) ℝ) :
    avgRelStateError Γ Y YRed =
      (1 / (M : ℝ)) * ∑ j : Fin M, ‖Y j - mapCols Γ (YRed j)‖ ^ 2 / ‖Y j‖ ^ 2 := rfl

/-- Hamiltonian energy error `|H(Γ(yRed(t))) - H(Γ(yRed(0)))|` used for linear wave ROMs whose
full-order trajectories conserve energy exactly. -/
noncomputable def hamErrorLin {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)) (t : ℝ) : ℝ :=
  |H (Γ (yRed t)) - H (Γ (yRed 0))|

/-- Definitional unfolding of `hamErrorLin`. -/
theorem hamErrorLin_def {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)) (t : ℝ) :
    hamErrorLin H Γ yRed t = |H (Γ (yRed t)) - H (Γ (yRed 0))| := rfl

/-- Hamiltonian energy error `|H(Γ(yRed(t))) - H(yFom(t))|` comparing reconstructed ROM energy
against the FOM trajectory energy at time `t`. -/
noncomputable def hamErrorNonlin {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r))
    (yFom : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℝ) : ℝ :=
  |H (Γ (yRed t)) - H (yFom t)|

/-- Definitional unfolding of `hamErrorNonlin`. -/
theorem hamErrorNonlin_def {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r))
    (yFom : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℝ) :
    hamErrorNonlin H Γ yRed yFom t = |H (Γ (yRed t)) - H (yFom t)| := rfl

/-- Nonnegativity of `avgRelProjError`. -/
theorem avgRelProjError_nonneg {M n r ns : ℕ}
    (Γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin M → Matrix (Fin n) (Fin ns) ℝ) :
    0 ≤ avgRelProjError Γq V Q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `avgRelStateError`. -/
theorem avgRelStateError_nonneg {M n r ns : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (Y : Fin M → Matrix (Fin n ⊕ Fin n) (Fin ns) ℝ)
    (YRed : Fin M → Matrix (Fin r ⊕ Fin r) (Fin ns) ℝ) :
    0 ≤ avgRelStateError Γ Y YRed :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Nonnegativity of `hamErrorLin`. -/
theorem hamErrorLin_nonneg {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)) (t : ℝ) :
    0 ≤ hamErrorLin H Γ yRed t :=
  abs_nonneg _

/-- Nonnegativity of `hamErrorNonlin`. -/
theorem hamErrorNonlin_nonneg {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r))
    (yFom : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (t : ℝ) :
    0 ≤ hamErrorNonlin H Γ yRed yFom t :=
  abs_nonneg _

/-- `avgRelProjError` vanishes whenever `Γq` reconstructs every snapshot matrix `Q i` from
`Vᵀ * Q i`. -/
theorem avgRelProjError_eq_zero_of_exact {M n r ns : ℕ}
    {Γq : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n)}
    {V : Matrix (Fin n) (Fin r) ℝ}
    {Q : Fin M → Matrix (Fin n) (Fin ns) ℝ}
    (hExact : ∀ i, mapCols Γq (Vᵀ * Q i) = Q i) :
    avgRelProjError Γq V Q = 0 := by
  simp [avgRelProjError_def, hExact]

/-- `avgRelStateError` vanishes whenever `Γ` reconstructs every FOM trajectory matrix `Y j` from
`YRed j`. -/
theorem avgRelStateError_eq_zero_of_exact {M n r ns : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {Y : Fin M → Matrix (Fin n ⊕ Fin n) (Fin ns) ℝ}
    {YRed : Fin M → Matrix (Fin r ⊕ Fin r) (Fin ns) ℝ}
    (hExact : ∀ j, mapCols Γ (YRed j) = Y j) :
    avgRelStateError Γ Y YRed = 0 := by
  simp [avgRelStateError_def, hExact]

/-- `hamErrorNonlin` vanishes whenever the reconstructed state `Γ (yRed t)` equals `yFom t`. -/
theorem hamErrorNonlin_eq_zero_of_exact {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    {yFom : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)} {t : ℝ}
    (hExact : Γ (yRed t) = yFom t) :
    hamErrorNonlin H Γ yRed yFom t = 0 := by
  simp [hamErrorNonlin_def, hExact]

/-- When the FOM trajectory conserves `H` and the initial ROM reconstruction matches `yFom 0`,
`hamErrorNonlin` coincides with `hamErrorLin`. -/
theorem hamErrorNonlin_eq_hamErrorLin {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    {yFom : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)} {t : ℝ}
    (hCons : H (yFom t) = H (yFom 0)) (hInit : Γ (yRed 0) = yFom 0) :
    hamErrorNonlin H Γ yRed yFom t = hamErrorLin H Γ yRed t := by
  rw [hamErrorNonlin_def, hamErrorLin_def, hCons, hInit]

/-- Exact vanishing of `hamErrorLin` along any trajectory of a canonical Hamiltonian ROM driven by
the pullback Hamiltonian `H ∘ Γ` (including LSL-ROM and SMG-QMCL-ROM). -/
theorem hamErrorLin_eq_zero_of_canonical_rom {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hH : Differentiable ℝ H) (hΓ : Differentiable ℝ Γ)
    (hy : ∀ s, HasDerivAt yRed (canonicalHamVec (H ∘ Γ) (yRed s)) s) (t : ℝ) :
    hamErrorLin H Γ yRed t = 0 := by
  have hCons := hamiltonian_conserved_of_canonical (hH.comp hΓ) hy t
  change H (Γ (yRed t)) = H (Γ (yRed 0)) at hCons
  rw [hamErrorLin_def, hCons, sub_self, abs_zero]

/-- Exact vanishing of `hamErrorLin` along every differentiable trajectory satisfying the SMG
projection for `qmclMap` when `Vqᵀ Vq = I_r` and `Vqᵀ Vqbar = 0`. -/
theorem hamErrorLin_qmclMap_eq_zero {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (hH : Differentiable ℝ H) (hy : Differentiable ℝ yRed)
    (hSMG : IsSMGProjected (qmclMap qRef pRef Vq Vqbar) H yRed) (t : ℝ) :
    hamErrorLin H (qmclMap qRef pRef Vq Vqbar) yRed t = 0 := by
  rw [hamErrorLin_def, smg_qmcl_conserves_hamiltonian qRef pRef hVq hOrth hH hy hSMG t,
    sub_self, abs_zero]

/-- When QMCL and BQ share the same reference position `qRef`, linear basis `Φ`, and quadratic
position basis matrix `Vbarq` (for example via identical position regularization parameter `γ_q`),
their average relative projection errors in `q` are identical. -/
theorem avgRelProjError_qmclPos_eq_bqPos {M n r ns : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (Q : Fin M → Matrix (Fin n) (Fin ns) ℝ) :
    avgRelProjError (qmclPos qRef Φ Vbarq) Φ Q =
      avgRelProjError
        (fun qRed ↦ fstQ n (bqMap qRef pRef Φ Φ Vbarq Vbarp (pairQP qRed 0))) Φ Q := by
  have hFun : (fun qRed ↦ fstQ n (bqMap qRef pRef Φ Φ Vbarq Vbarp (pairQP qRed 0))) =
      qmclPos qRef Φ Vbarq := by
    funext qRed
    rw [fstQ_bqMap, fstQ_pairQP, ← qmclPos_def]
  rw [hFun]

end ErrorMeasures

end Papers.arxiv_2305_15490
