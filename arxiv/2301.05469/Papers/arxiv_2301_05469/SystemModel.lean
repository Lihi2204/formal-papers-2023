module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v1),
   https://arxiv.org/abs/2301.05469v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Multi-Active/Passive-IRS System Model and Cascaded LoS Channels

This module formalizes the physical-layer system model for downlink wireless information and
power transfer (WIT/WPT) from an $M$-antenna base station (BS) to a single-antenna user via a
multi-reflection line-of-sight (LoS) path consisting of $J$ intelligent reflecting surfaces
(IRSs), where one surface at index $l \in \{1, \dots, J\}$ is an active IRS (AIRS) with $N_a$
elements and the remaining $J - 1$ surfaces are passive IRSs (PIRSs) with $N_p$ elements each.

## Main declarations

* `ulaSteeringVec`, `ulaSteeringEuclidean`, `bsTransmitSteering`, `upaSteeringMatrix`,
  `upaNormalizedVec`, `upaSteeringVec`: uniform linear array (ULA) and uniform planar array
  (UPA) steering vectors built on `InformationTheory.steeringVector` and
  `InformationTheory.upaResponse` via `Matrix.kronecker` and `finProdFinEquiv`, with
  unit-modulus entry and norm-squared lemmas.
* `nodeDim`, `pathGain`, `bsAirsDist`, `airsUserDist`, `channelConstCt`, `channelConstCa`:
  IRS element count selector, free-space LoS path gain, BS-to-AIRS and AIRS-to-user distances,
  and normalized channel power constants.
* `phaseDiag`, `isUnimodularDiag_phaseDiag`, `rankOneLoSChannel`,
  `rankOneLoSChannel_upaSteeringVec_eq_losChannelMatrix`, `bsToIrsChannel`, `irsToIrsChannel`,
  `irsToUserRow`, `steeringAlignment`, `steeringAlignment_eq_singleReflectChannel`,
  `norm_steeringAlignment_le_of_isUnimodularDiag`: diagonal unit-modulus phase-shift reflection
  matrix (`InformationTheory.phaseShiftDiag`), rank-one LoS channel matrices linked to
  `InformationTheory.losChannelMatrix`, and per-IRS steering alignment scalar linked to
  `InformationTheory.singleReflectChannel` with sum and triangle-bound lemmas.
* `txPrefixChan`, `txAirsChannel`, `rxSuffixChan`, `airsRxRow`: recursive matrix products for
  the BS-to-AIRS and AIRS-to-user cascaded channels, closed-form identities `txAirsChannel_eq`
  and `airsRxRow_eq`, end-to-end scalar identity `endToEndScalar_eq`, per-element power
  invariance `txAirsChannel_entry_normSq_eq`, norm-squared identities
  `airsRxRow_mul_phaseDiag_normSq_eq` and `airsRxRow_normSq_eq`, and the counterexample witness
  `airsRxRow_paperEq_counterexample`.

## Source correspondence

Corresponds to Section II and channel constants in Section III of
`Deployment_CL_final.tex` (`arXiv:2301.05469v1`):
* ULA and UPA steering vectors (`\bm u(\varsigma, M')`, `\tilde{\bm h}_{0,1,t}`,
  `\tilde{\bm s}_{k,k+1,t}`): `ulaSteeringVec`, `ulaSteeringEuclidean`, `bsTransmitSteering`,
  `upaSteeringMatrix`, `upaNormalizedVec`, `upaSteeringVec`.
* Equations (1)--(3) ($\bm H_{0,1}$, $\bm S_{k-1,k}$, $\bm g^{\sf H}_{J,J+1}$):
  `bsToIrsChannel`, `irsToIrsChannel`, `irsToUserRow`.
* Equation (4) (`\label{Eq:Tx-AIRS channel}`, $\bm h_{TA}(l)$): `txAirsChannel_eq`.
* Equation (5) (`\label{Eq:AIRS-Rx channel}`, $\bm h^{\sf H}_{AR}(l)$): `airsRxRow_eq`
  (repaired with the $l$-th outgoing steering vector $\tilde{\bm s}^{\sf H}_{l,l+1,t}$).
* Distances $D_1, D_2$, path gains $\kappa_B, \kappa_I, \kappa_U$, alignment scalars $A_k$, and
  constants $C_t, C_a$: `bsAirsDist`, `airsUserDist`, `pathGain`, `steeringAlignment`,
  `channelConstCt`, `channelConstCa`.

## Formalization Notes

* Equation (5) (`\label{Eq:AIRS-Rx channel}`, line 170 of `Deployment_CL_final.tex`,
  `arXiv:2301.05469v1`): the closed-form RHS writes $\tilde{\bm s}^{\sf H}_{J,J+1,t}$ instead
  of $\tilde{\bm s}^{\sf H}_{l,l+1,t}$. Verified by `airsRxRow_eq` and the concrete witness
  `airsRxRow_paperEq_counterexample` ($J = 2, l = 1, N_a = N_p = 2$).
-/

public section

namespace Papers.arxiv_2301_05469

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### Private Complex Exponential and Matrix Helpers -/

section PrivateHelpers

private lemma norm_exp_neg_I_mul_two_pi_div (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (2 * Real.pi * (a : ℂ) / (b : ℂ)))‖ = 1 := by
  have h : -Complex.I * (2 * Real.pi * (a : ℂ) / (b : ℂ)) =
      Complex.I * ((-(2 * Real.pi * a / b) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

private lemma mul_one_by_one {m : Type*} (u : Matrix m (Fin 1) ℂ)
    (X : Matrix (Fin 1) (Fin 1) ℂ) : u * X = (X 0 0) • u := by
  ext i j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp [Matrix.mul_apply, mul_comm]

private lemma one_by_one_mul {n : Type*} (X : Matrix (Fin 1) (Fin 1) ℂ)
    (v : Matrix (Fin 1) n ℂ) : X * v = (X 0 0) • v := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [Matrix.mul_apply]

private lemma vecMulVec_star_eq {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    Matrix.vecMulVec u (star v) =
      Matrix.replicateCol (Fin 1) u * (Matrix.replicateCol (Fin 1) v)ᴴ := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply]

end PrivateHelpers

/-! ### ULA and UPA Steering Vectors -/

section SteeringVectors

/-- Uniform linear array (ULA) steering vector of length `M` with normalized spatial angle
`ζ` (`m ↦ exp (-I * π * m * ζ)`). -/
@[expose] public noncomputable def ulaSteeringVec (ζ : ℝ) (M : ℕ) : Fin M → ℂ :=
  InformationTheory.steeringVector ζ M

/-- Definitional unfolding of `ulaSteeringVec`. -/
theorem ulaSteeringVec_def (ζ : ℝ) (M : ℕ) :
    ulaSteeringVec ζ M =
      fun m : Fin M ↦ Complex.exp (-Complex.I * Real.pi * ((m : ℕ) : ℂ) * ζ) :=
  InformationTheory.steeringVector_def ζ M

/-- Entrywise evaluation of `ulaSteeringVec`. -/
@[simp]
theorem ulaSteeringVec_apply (ζ : ℝ) (M : ℕ) (m : Fin M) :
    ulaSteeringVec ζ M m = Complex.exp (-Complex.I * Real.pi * ((m : ℕ) : ℂ) * ζ) :=
  InformationTheory.steeringVector_apply ζ M m

/-- ULA steering vector embedded in `EuclideanSpace ℂ (Fin M)`. -/
noncomputable def ulaSteeringEuclidean (ζ : ℝ) (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (ulaSteeringVec ζ M)

/-- Definitional unfolding of `ulaSteeringEuclidean`. -/
theorem ulaSteeringEuclidean_def (ζ : ℝ) (M : ℕ) :
    ulaSteeringEuclidean ζ M = WithLp.toLp 2 (ulaSteeringVec ζ M) := by
  rfl

/-- Entrywise evaluation of `ulaSteeringEuclidean`. -/
@[simp]
theorem ulaSteeringEuclidean_apply (ζ : ℝ) (M : ℕ) (m : Fin M) :
    ulaSteeringEuclidean ζ M m = ulaSteeringVec ζ M m := by
  rfl

/-- Base-station transmit ULA steering vector
`\tilde{h}_{0,1,t} = u((2d / λ) cos φ^t_{0,1}, M)` with antenna spacing `d`, wavelength `lam`,
departure angle `φ01t`, and `M` antennas. -/
noncomputable def bsTransmitSteering (d lam φ01t : ℝ) (M : ℕ) : Fin M → ℂ :=
  InformationTheory.steeringVector (2 * d / lam * Real.cos φ01t) M

/-- Definitional unfolding of `bsTransmitSteering`. -/
theorem bsTransmitSteering_def (d lam φ01t : ℝ) (M : ℕ) :
    bsTransmitSteering d lam φ01t M =
      InformationTheory.steeringVector (2 * d / lam * Real.cos φ01t) M := by
  rfl

/-- Entrywise evaluation of `bsTransmitSteering`. -/
@[simp]
theorem bsTransmitSteering_apply (d lam φ01t : ℝ) (M : ℕ) (m : Fin M) :
    bsTransmitSteering d lam φ01t M m =
      InformationTheory.steeringVector (2 * d / lam * Real.cos φ01t) M m := by
  rfl

/-- Every entry of `bsTransmitSteering` has unit modulus. -/
theorem norm_bsTransmitSteering_apply (d lam φ01t : ℝ) (M : ℕ) (m : Fin M) :
    ‖bsTransmitSteering d lam φ01t M m‖ = 1 :=
  InformationTheory.norm_steeringVector (2 * d / lam * Real.cos φ01t) M m

/-- Uniform planar array (UPA) steering matrix formed as the Kronecker product of `x`-axis
and `z`-axis ULA column vectors. -/
noncomputable def upaSteeringMatrix (ζx ζz : ℝ) (Nx Nz : ℕ) :
    Matrix (Fin Nx × Fin Nz) (Fin 1 × Fin 1) ℂ :=
  (Matrix.replicateCol (Fin 1) (InformationTheory.steeringVector ζx Nx)) ⊗ₖ
    (Matrix.replicateCol (Fin 1) (InformationTheory.steeringVector ζz Nz))

/-- Definitional unfolding of `upaSteeringMatrix`. -/
theorem upaSteeringMatrix_def (ζx ζz : ℝ) (Nx Nz : ℕ) :
    upaSteeringMatrix ζx ζz Nx Nz =
      (Matrix.replicateCol (Fin 1) (InformationTheory.steeringVector ζx Nx)) ⊗ₖ
        (Matrix.replicateCol (Fin 1) (InformationTheory.steeringVector ζz Nz)) := by
  rfl

/-- Entrywise evaluation of `upaSteeringMatrix`. -/
@[simp]
theorem upaSteeringMatrix_apply (ζx ζz : ℝ) (Nx Nz : ℕ) (ix : Fin Nx) (iz : Fin Nz)
    (jx jz : Fin 1) :
    upaSteeringMatrix ζx ζz Nx Nz (ix, iz) (jx, jz) =
      InformationTheory.steeringVector ζx Nx ix *
        InformationTheory.steeringVector ζz Nz iz := by
  rfl

/-- Normalized uniform planar array (UPA) steering vector of length `Nx * Nz` for spatial
frequency pair `(ζx, ζz)`, obtained by reindexing `upaSteeringMatrix` via
`finProdFinEquiv.symm`. -/
noncomputable def upaNormalizedVec (ζx ζz : ℝ) (Nx Nz : ℕ) : Fin (Nx * Nz) → ℂ :=
  fun k ↦ upaSteeringMatrix ζx ζz Nx Nz (finProdFinEquiv.symm k) (0, 0)

/-- Definitional unfolding of `upaNormalizedVec`. -/
theorem upaNormalizedVec_def (ζx ζz : ℝ) (Nx Nz : ℕ) :
    upaNormalizedVec ζx ζz Nx Nz =
      fun k ↦ upaSteeringMatrix ζx ζz Nx Nz (finProdFinEquiv.symm k) (0, 0) := by
  rfl

/-- Entrywise evaluation of `upaNormalizedVec`. -/
@[simp]
theorem upaNormalizedVec_apply (ζx ζz : ℝ) (Nx Nz : ℕ) (k : Fin (Nx * Nz)) :
    upaNormalizedVec ζx ζz Nx Nz k =
      upaSteeringMatrix ζx ζz Nx Nz (finProdFinEquiv.symm k) (0, 0) := by
  rfl

/-- Kronecker product entry formula for `upaNormalizedVec` at `finProdFinEquiv (ix, iz)`. -/
theorem upaNormalizedVec_finProdFinEquiv (ζx ζz : ℝ) (Nx Nz : ℕ)
    (ix : Fin Nx) (iz : Fin Nz) :
    upaNormalizedVec ζx ζz Nx Nz (finProdFinEquiv (ix, iz)) =
      InformationTheory.steeringVector ζx Nx ix *
        InformationTheory.steeringVector ζz Nz iz := by
  rw [upaNormalizedVec_apply, Equiv.symm_apply_apply, upaSteeringMatrix_apply]

/-- Every entry of `upaNormalizedVec` has unit modulus. -/
theorem norm_upaNormalizedVec_apply (ζx ζz : ℝ) (Nx Nz : ℕ) (k : Fin (Nx * Nz)) :
    ‖upaNormalizedVec ζx ζz Nx Nz k‖ = 1 := by
  rw [upaNormalizedVec_apply, upaSteeringMatrix_apply, norm_mul,
    InformationTheory.norm_steeringVector, InformationTheory.norm_steeringVector, mul_one]

/-- The sum of squared entry norms of `upaNormalizedVec` equals `Nx * Nz`. -/
theorem sum_norm_sq_upaNormalizedVec (ζx ζz : ℝ) (Nx Nz : ℕ) :
    ∑ k : Fin (Nx * Nz), ‖upaNormalizedVec ζx ζz Nx Nz k‖ ^ 2 = (Nx : ℝ) * (Nz : ℝ) := by
  simp_rw [norm_upaNormalizedVec_apply]
  simp

/-- Physical uniform planar array (UPA) steering vector of length `Nx * Nz` for element spacing
`d`, wavelength `lam`, azimuth `az`, and elevation `el`, reindexing
`InformationTheory.upaResponse d lam az el Nx Nz` via `finProdFinEquiv.symm`. -/
noncomputable def upaSteeringVec (d lam az el : ℝ) (Nx Nz : ℕ) : Fin (Nx * Nz) → ℂ :=
  fun k ↦ InformationTheory.upaResponse d lam az el Nx Nz (finProdFinEquiv.symm k)

/-- Definitional unfolding of `upaSteeringVec`. -/
theorem upaSteeringVec_def (d lam az el : ℝ) (Nx Nz : ℕ) :
    upaSteeringVec d lam az el Nx Nz =
      fun k ↦ InformationTheory.upaResponse d lam az el Nx Nz (finProdFinEquiv.symm k) := by
  rfl

/-- Entrywise evaluation of `upaSteeringVec`. -/
@[simp]
theorem upaSteeringVec_apply (d lam az el : ℝ) (Nx Nz : ℕ) (k : Fin (Nx * Nz)) :
    upaSteeringVec d lam az el Nx Nz k =
      InformationTheory.upaResponse d lam az el Nx Nz (finProdFinEquiv.symm k) := by
  rfl

/-- Kronecker product entry formula for `upaSteeringVec` at `finProdFinEquiv (ix, iz)`. -/
theorem upaSteeringVec_finProdFinEquiv (d lam az el : ℝ) (Nx Nz : ℕ)
    (ix : Fin Nx) (iz : Fin Nz) :
    upaSteeringVec d lam az el Nx Nz (finProdFinEquiv (ix, iz)) =
      InformationTheory.steeringVector (2 * d / lam * Real.cos az * Real.sin el) Nx ix *
        InformationTheory.steeringVector (2 * d / lam * Real.cos el) Nz iz := by
  rw [upaSteeringVec_apply, Equiv.symm_apply_apply, InformationTheory.upaResponse_apply]

/-- Relation between physical `upaSteeringVec` and spatial-frequency `upaNormalizedVec`. -/
theorem upaSteeringVec_eq_upaNormalizedVec (d lam az el : ℝ) (Nx Nz : ℕ) :
    upaSteeringVec d lam az el Nx Nz =
      upaNormalizedVec (2 * d / lam * Real.cos az * Real.sin el)
        (2 * d / lam * Real.cos el) Nx Nz := by
  ext k
  rw [upaSteeringVec_apply, InformationTheory.upaResponse_apply, upaNormalizedVec_apply,
    upaSteeringMatrix_apply]

/-- Kronecker-product column-matrix factorization of `upaSteeringVec` via
`InformationTheory.upaResponse_eq_kronecker`. -/
theorem upaSteeringVec_eq_kronecker (d lam az el : ℝ) (Nx Nz : ℕ) :
    Matrix.replicateCol (Fin 1 × Fin 1)
        (upaSteeringVec d lam az el Nx Nz ∘ finProdFinEquiv) =
      (Matrix.replicateCol (Fin 1)
        (InformationTheory.steeringVector (2 * d / lam * Real.cos az * Real.sin el) Nx)) ⊗ₖ
      (Matrix.replicateCol (Fin 1)
        (InformationTheory.steeringVector (2 * d / lam * Real.cos el) Nz)) := by
  have hcomp :
      upaSteeringVec d lam az el Nx Nz ∘ finProdFinEquiv =
        InformationTheory.upaResponse d lam az el Nx Nz := by
    ext i
    simp
  rw [hcomp]
  exact InformationTheory.upaResponse_eq_kronecker d lam az el Nx Nz

/-- Every entry of `ulaSteeringVec` has unit modulus. -/
theorem norm_ulaSteeringVec_apply (ζ : ℝ) (M : ℕ) (m : Fin M) :
    ‖ulaSteeringVec ζ M m‖ = 1 :=
  InformationTheory.norm_steeringVector ζ M m

/-- The sum of squared entry norms of `ulaSteeringVec` equals `M`. -/
theorem sum_norm_sq_ulaSteeringVec (ζ : ℝ) (M : ℕ) :
    ∑ m : Fin M, ‖ulaSteeringVec ζ M m‖ ^ 2 = (M : ℝ) := by
  simp_rw [norm_ulaSteeringVec_apply]
  simp

/-- The squared Euclidean norm of `ulaSteeringEuclidean` equals `M`. -/
theorem norm_sq_ulaSteeringEuclidean (ζ : ℝ) (M : ℕ) :
    ‖ulaSteeringEuclidean ζ M‖ ^ 2 = (M : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [ulaSteeringEuclidean_apply, norm_ulaSteeringVec_apply]
  simp

/-- Every entry of `upaSteeringVec` has unit modulus. -/
theorem norm_upaSteeringVec_apply (d lam az el : ℝ) (Nx Nz : ℕ) (k : Fin (Nx * Nz)) :
    ‖upaSteeringVec d lam az el Nx Nz k‖ = 1 :=
  InformationTheory.norm_upaResponse d lam az el Nx Nz (finProdFinEquiv.symm k)

/-- The sum of squared entry norms of `upaSteeringVec` equals `Nx * Nz`. -/
theorem sum_norm_sq_upaSteeringVec (d lam az el : ℝ) (Nx Nz : ℕ) :
    ∑ k : Fin (Nx * Nz), ‖upaSteeringVec d lam az el Nx Nz k‖ ^ 2 = (Nx : ℝ) * (Nz : ℝ) := by
  simp_rw [norm_upaSteeringVec_apply]
  simp

end SteeringVectors

/-! ### Dimensions, Distances, Path Gains, and Channel Constants -/

section Parameters

/-- Number of reflecting elements at IRS node `k`, equal to `Na` at the active IRS index `l`
and `Np` at every passive IRS index `k ≠ l`. -/
def nodeDim (l Na Np k : ℕ) : ℕ :=
  if k = l then Na else Np

/-- Definitional unfolding of `nodeDim`. -/
theorem nodeDim_def (l Na Np k : ℕ) :
    nodeDim l Na Np k = if k = l then Na else Np := by
  rfl

/-- At the active IRS index `l`, `nodeDim` evaluates to `Na`. -/
@[simp]
theorem nodeDim_self (l Na Np : ℕ) : nodeDim l Na Np l = Na := by
  rw [nodeDim_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- At any passive IRS index `k ≠ l`, `nodeDim` evaluates to `Np`. -/
@[simp]
theorem nodeDim_of_ne {l Na Np k : ℕ} (hk : k ≠ l) : nodeDim l Na Np k = Np := by
  rw [nodeDim_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- `nodeDim` is positive whenever both `Na` and `Np` are positive. -/
theorem nodeDim_pos {l Na Np k : ℕ} (ha : 0 < Na) (hp : 0 < Np) :
    0 < nodeDim l Na Np k := by
  rw [nodeDim_def]
  split_ifs <;> assumption

/-- Free-space line-of-sight amplitude path gain `√β₀ / dist ^ (α / 2)`. -/
noncomputable def pathGain (beta0 dist alpha : ℝ) : ℝ :=
  Real.sqrt beta0 / dist ^ (alpha / 2)

/-- Definitional unfolding of `pathGain`. -/
theorem pathGain_def (beta0 dist alpha : ℝ) :
    pathGain beta0 dist alpha = Real.sqrt beta0 / dist ^ (alpha / 2) := by
  rfl

/-- `pathGain` is positive when `beta0 > 0` and `dist > 0`. -/
theorem pathGain_pos {beta0 dist alpha : ℝ} (hβ : 0 < beta0) (hd : 0 < dist) :
    0 < pathGain beta0 dist alpha := by
  rw [pathGain_def]
  exact div_pos (Real.sqrt_pos.mpr hβ) (Real.rpow_pos_of_pos hd _)

/-- `pathGain` is nonnegative when `dist ≥ 0`. -/
theorem pathGain_nonneg {beta0 dist alpha : ℝ} (hd : 0 ≤ dist) :
    0 ≤ pathGain beta0 dist alpha := by
  rw [pathGain_def]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hd _)

/-- Squared path gain `pathGain beta0 dist alpha ^ 2 = beta0 / dist ^ alpha` when `beta0 ≥ 0`
and `dist ≥ 0`. -/
theorem pathGain_sq {beta0 dist alpha : ℝ} (hβ : 0 ≤ beta0) (hd : 0 ≤ dist) :
    pathGain beta0 dist alpha ^ 2 = beta0 / dist ^ alpha := by
  rw [pathGain_def, div_pow, Real.sq_sqrt hβ, ← Real.rpow_natCast, ← Real.rpow_mul hd]
  norm_num

/-- Total propagation distance from the BS to AIRS `l`. -/
noncomputable def bsAirsDist (dB dI : ℝ) (l : ℕ) : ℝ :=
  dB + ((l : ℝ) - 1) * dI

/-- Definitional unfolding of `bsAirsDist`. -/
theorem bsAirsDist_def (dB dI : ℝ) (l : ℕ) :
    bsAirsDist dB dI l = dB + ((l : ℝ) - 1) * dI := by
  rfl

/-- At `l = 1`, `bsAirsDist` equals `dB`. -/
@[simp]
theorem bsAirsDist_one (dB dI : ℝ) : bsAirsDist dB dI 1 = dB := by
  rw [bsAirsDist_def]
  ring

/-- Stepping `l` by `1` increases `bsAirsDist` by `dI`. -/
theorem bsAirsDist_succ (dB dI : ℝ) (l : ℕ) :
    bsAirsDist dB dI (l + 1) = bsAirsDist dB dI l + dI := by
  rw [bsAirsDist_def, bsAirsDist_def]
  push_cast
  ring

/-- `bsAirsDist` rewritten with natural-number subtraction `l - 1` when `1 ≤ l`. -/
theorem bsAirsDist_eq_add_natSub {dB dI : ℝ} {l : ℕ} (hl : 1 ≤ l) :
    bsAirsDist dB dI l = dB + ((l - 1 : ℕ) : ℝ) * dI := by
  rw [bsAirsDist_def, Nat.cast_sub hl, Nat.cast_one]

/-- Total propagation distance from AIRS `l` to the user. -/
noncomputable def airsUserDist (dU dI : ℝ) (J l : ℕ) : ℝ :=
  dU + ((J : ℝ) - l) * dI

/-- Definitional unfolding of `airsUserDist`. -/
theorem airsUserDist_def (dU dI : ℝ) (J l : ℕ) :
    airsUserDist dU dI J l = dU + ((J : ℝ) - l) * dI := by
  rfl

/-- At `l = J`, `airsUserDist` equals `dU`. -/
@[simp]
theorem airsUserDist_self (dU dI : ℝ) (J : ℕ) : airsUserDist dU dI J J = dU := by
  rw [airsUserDist_def]
  ring

/-- `airsUserDist` rewritten with natural-number subtraction `J - l` when `l ≤ J`. -/
theorem airsUserDist_eq_add_natSub {dU dI : ℝ} {J l : ℕ} (hlJ : l ≤ J) :
    airsUserDist dU dI J l = dU + ((J - l : ℕ) : ℝ) * dI := by
  rw [airsUserDist_def, Nat.cast_sub hlJ]

/-- BS-side effective power constant `Pt * M * κB ^ 2`. -/
noncomputable def channelConstCt (Pt : ℝ) (M : ℕ) (κB : ℝ) : ℝ :=
  Pt * M * κB ^ 2

/-- Definitional unfolding of `channelConstCt`. -/
theorem channelConstCt_def (Pt : ℝ) (M : ℕ) (κB : ℝ) :
    channelConstCt Pt M κB = Pt * M * κB ^ 2 := by
  rfl

/-- `channelConstCt` is positive when `Pt > 0`, `M > 0`, and `κB ≠ 0`. -/
theorem channelConstCt_pos {Pt : ℝ} {M : ℕ} {κB : ℝ}
    (hPt : 0 < Pt) (hM : 0 < M) (hκ : κB ≠ 0) :
    0 < channelConstCt Pt M κB := by
  rw [channelConstCt_def]
  exact mul_pos (mul_pos hPt (Nat.cast_pos.mpr hM)) (sq_pos_of_ne_zero hκ)

/-- AIRS-side effective power constant `Pa * Na * κU ^ 2`. -/
noncomputable def channelConstCa (Pa : ℝ) (Na : ℕ) (κU : ℝ) : ℝ :=
  Pa * Na * κU ^ 2

/-- Definitional unfolding of `channelConstCa`. -/
theorem channelConstCa_def (Pa : ℝ) (Na : ℕ) (κU : ℝ) :
    channelConstCa Pa Na κU = Pa * Na * κU ^ 2 := by
  rfl

/-- `channelConstCa` is positive when `Pa > 0`, `Na > 0`, and `κU ≠ 0`. -/
theorem channelConstCa_pos {Pa : ℝ} {Na : ℕ} {κU : ℝ}
    (hPa : 0 < Pa) (hNa : 0 < Na) (hκ : κU ≠ 0) :
    0 < channelConstCa Pa Na κU := by
  rw [channelConstCa_def]
  exact mul_pos (mul_pos hPa (Nat.cast_pos.mpr hNa)) (sq_pos_of_ne_zero hκ)

end Parameters

/-! ### Reflection Matrices, LoS Channels, and Steering Alignments -/

section Channels

/-- Diagonal unit-modulus IRS phase-shift reflection matrix `diag (exp (I * θ n))`. -/
@[expose] public noncomputable def phaseDiag {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  InformationTheory.phaseShiftDiag θ

/-- Definitional unfolding of `phaseDiag`. -/
theorem phaseDiag_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseDiag θ = Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * θ n)) :=
  InformationTheory.phaseShiftDiag_def θ

/-- Diagonal entry of `phaseDiag`. -/
@[simp]
theorem phaseDiag_apply_same {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    phaseDiag θ i i = Complex.exp (Complex.I * θ i) :=
  InformationTheory.phaseShiftDiag_apply_self θ i

/-- Off-diagonal entries of `phaseDiag` vanish. -/
@[simp]
theorem phaseDiag_apply_ne {N : ℕ} (θ : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    phaseDiag θ i j = 0 :=
  InformationTheory.phaseShiftDiag_apply_ne θ hij

/-- Every `phaseDiag θ` is unimodular diagonal. -/
theorem isUnimodularDiag_phaseDiag {N : ℕ} (θ : Fin N → ℝ) :
    InformationTheory.IsUnimodularDiag (phaseDiag θ) :=
  InformationTheory.isUnimodularDiag_phaseShiftDiag θ

/-- Every diagonal entry of `phaseDiag` has unit modulus. -/
theorem norm_phaseDiag_diag {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    ‖phaseDiag θ i i‖ = 1 :=
  (isUnimodularDiag_phaseDiag θ).norm_diag i

/-- `phaseDiag θ` is unitary on the left: `(phaseDiag θ)ᴴ * phaseDiag θ = 1`. -/
@[simp]
theorem phaseDiag_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (phaseDiag θ)ᴴ * phaseDiag θ = 1 :=
  (isUnimodularDiag_phaseDiag θ).conjTranspose_mul

/-- `phaseDiag θ` is unitary on the right: `phaseDiag θ * (phaseDiag θ)ᴴ = 1`. -/
@[simp]
theorem phaseDiag_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℝ) :
    phaseDiag θ * (phaseDiag θ)ᴴ = 1 :=
  (isUnimodularDiag_phaseDiag θ).mul_conjTranspose

/-- Rank-one LoS MIMO channel matrix
`κ * exp (-I * 2π * dist / lam) • Matrix.vecMulVec sr (star st)`. -/
noncomputable def rankOneLoSChannel (κ dist lam : ℝ) {N₂ N₁ : ℕ}
    (sr : Fin N₂ → ℂ) (st : Fin N₁ → ℂ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  ((κ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dist / lam))) •
    Matrix.vecMulVec sr (star st)

/-- Definitional unfolding of `rankOneLoSChannel`. -/
theorem rankOneLoSChannel_def (κ dist lam : ℝ) {N₂ N₁ : ℕ}
    (sr : Fin N₂ → ℂ) (st : Fin N₁ → ℂ) :
    rankOneLoSChannel κ dist lam sr st =
      ((κ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dist / lam))) •
        Matrix.vecMulVec sr (star st) := by
  rfl

/-- Entrywise evaluation of `rankOneLoSChannel`. -/
@[simp]
theorem rankOneLoSChannel_apply (κ dist lam : ℝ) {N₂ N₁ : ℕ}
    (sr : Fin N₂ → ℂ) (st : Fin N₁ → ℂ) (i : Fin N₂) (j : Fin N₁) :
    rankOneLoSChannel κ dist lam sr st i j =
      (κ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dist / lam)) * sr i * star (st j) := by
  rw [rankOneLoSChannel_def, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Pi.star_apply]
  ring

/-- Link between `rankOneLoSChannel` on physical UPA steering vectors `upaSteeringVec` and
`InformationTheory.losChannelMatrix`. -/
theorem rankOneLoSChannel_upaSteeringVec_eq_losChannelMatrix
    (κ dist lam d azR elR azT elT : ℝ) (mrh mrv mth mtv : ℕ) :
    rankOneLoSChannel κ dist lam
        (upaSteeringVec d lam azR elR mrh mrv) (upaSteeringVec d lam azT elT mth mtv) =
      (InformationTheory.losChannelMatrix
        ((κ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dist / lam)))
        d lam azR elR azT elT mrh mrv mth mtv).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  rw [rankOneLoSChannel_apply, Matrix.submatrix_apply, InformationTheory.losChannelMatrix_apply,
    upaSteeringVec_apply, upaSteeringVec_apply]

/-- BS-to-IRS 1 LoS channel matrix. -/
noncomputable def bsToIrsChannel (κB dB lam : ℝ) {N₁ M : ℕ}
    (sr : Fin N₁ → ℂ) (ht : Fin M → ℂ) : Matrix (Fin N₁) (Fin M) ℂ :=
  rankOneLoSChannel κB dB lam sr ht

/-- Definitional unfolding of `bsToIrsChannel`. -/
theorem bsToIrsChannel_def (κB dB lam : ℝ) {N₁ M : ℕ}
    (sr : Fin N₁ → ℂ) (ht : Fin M → ℂ) :
    bsToIrsChannel κB dB lam sr ht = rankOneLoSChannel κB dB lam sr ht := by
  rfl

/-- Entrywise evaluation of `bsToIrsChannel`. -/
@[simp]
theorem bsToIrsChannel_apply (κB dB lam : ℝ) {N₁ M : ℕ}
    (sr : Fin N₁ → ℂ) (ht : Fin M → ℂ) (i : Fin N₁) (j : Fin M) :
    bsToIrsChannel κB dB lam sr ht i j =
      (κB : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dB / lam)) * sr i * star (ht j) :=
  rankOneLoSChannel_apply κB dB lam sr ht i j

/-- Inter-IRS LoS channel matrix from an IRS of size `N₁` to an IRS of size `N₂`. -/
noncomputable def irsToIrsChannel (κI dI lam : ℝ) {N₂ N₁ : ℕ}
    (sr : Fin N₂ → ℂ) (st : Fin N₁ → ℂ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  rankOneLoSChannel κI dI lam sr st

/-- Definitional unfolding of `irsToIrsChannel`. -/
theorem irsToIrsChannel_def (κI dI lam : ℝ) {N₂ N₁ : ℕ}
    (sr : Fin N₂ → ℂ) (st : Fin N₁ → ℂ) :
    irsToIrsChannel κI dI lam sr st = rankOneLoSChannel κI dI lam sr st := by
  rfl

/-- Entrywise evaluation of `irsToIrsChannel`. -/
@[simp]
theorem irsToIrsChannel_apply (κI dI lam : ℝ) {N₂ N₁ : ℕ}
    (sr : Fin N₂ → ℂ) (st : Fin N₁ → ℂ) (i : Fin N₂) (j : Fin N₁) :
    irsToIrsChannel κI dI lam sr st i j =
      (κI : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dI / lam)) * sr i * star (st j) :=
  rankOneLoSChannel_apply κI dI lam sr st i j

/-- Final IRS-to-user row channel vector `κU * exp (-I * 2π * dU / lam) • sOutᴴ`. -/
noncomputable def irsToUserRow (κU dU lam : ℝ) {N : ℕ}
    (sOut : Fin N → ℂ) : Matrix (Fin 1) (Fin N) ℂ :=
  ((κU : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dU / lam))) •
    (Matrix.replicateCol (Fin 1) sOut)ᴴ

/-- Definitional unfolding of `irsToUserRow`. -/
theorem irsToUserRow_def (κU dU lam : ℝ) {N : ℕ} (sOut : Fin N → ℂ) :
    irsToUserRow κU dU lam sOut =
      ((κU : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dU / lam))) •
        (Matrix.replicateCol (Fin 1) sOut)ᴴ := by
  rfl

/-- Entrywise evaluation of `irsToUserRow`. -/
@[simp]
theorem irsToUserRow_apply (κU dU lam : ℝ) {N : ℕ} (sOut : Fin N → ℂ)
    (i : Fin 1) (j : Fin N) :
    irsToUserRow κU dU lam sOut i j =
      (κU : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * dU / lam)) * star (sOut j) := by
  rw [irsToUserRow_def, Matrix.smul_apply, Matrix.conjTranspose_replicateCol,
    Matrix.replicateRow_apply, smul_eq_mul, Pi.star_apply]

/-- Complex steering alignment scalar `(stᴴ * Φ * sr) 0 0` across an IRS with reflection
matrix `Φ`. -/
noncomputable def steeringAlignment {N : ℕ} (st sr : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ((Matrix.replicateCol (Fin 1) st)ᴴ * Φ * Matrix.replicateCol (Fin 1) sr) 0 0

/-- Definitional unfolding of `steeringAlignment`. -/
theorem steeringAlignment_def {N : ℕ} (st sr : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    steeringAlignment st sr Φ =
      ((Matrix.replicateCol (Fin 1) st)ᴴ * Φ * Matrix.replicateCol (Fin 1) sr) 0 0 := by
  rfl

/-- Double-sum expansion of `steeringAlignment`. -/
theorem steeringAlignment_eq_sum {N : ℕ} (st sr : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    steeringAlignment st sr Φ =
      ∑ i : Fin N, ∑ j : Fin N, star (st i) * Φ i j * sr j := by
  rw [steeringAlignment_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_replicateCol, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- For any unimodular diagonal reflection matrix `Φ`, `steeringAlignment st sr Φ` coincides
with `InformationTheory.singleReflectChannel 0 st sr Φ`. -/
theorem steeringAlignment_eq_singleReflectChannel {N : ℕ} (st sr : Fin N → ℂ)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : InformationTheory.IsUnimodularDiag Φ) :
    steeringAlignment st sr Φ = InformationTheory.singleReflectChannel 0 st sr Φ := by
  rw [steeringAlignment_eq_sum, InformationTheory.singleReflectChannel_def, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    rw [hΦ.off_diag hji.symm, mul_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Diagonal-phase expansion of `steeringAlignment` when `Φ = phaseDiag θ`. -/
theorem steeringAlignment_phaseDiag {N : ℕ} (st sr : Fin N → ℂ) (θ : Fin N → ℝ) :
    steeringAlignment st sr (phaseDiag θ) =
      ∑ n : Fin N, star (st n) * Complex.exp (Complex.I * θ n) * sr n := by
  rw [steeringAlignment_eq_singleReflectChannel st sr (isUnimodularDiag_phaseDiag θ)]
  change InformationTheory.singleReflectChannel 0 st sr (InformationTheory.phaseShiftDiag θ) = _
  rw [InformationTheory.singleReflectChannel_phaseShiftDiag, zero_add]

/-- Reindexing `st`, `sr`, and `θ` along a `Fin.cast` preserves `steeringAlignment`. -/
theorem steeringAlignment_comp_finCast {n m : ℕ} (h : n = m)
    (st sr : Fin m → ℂ) (θ : Fin m → ℝ) :
    steeringAlignment (st ∘ Fin.cast h) (sr ∘ Fin.cast h) (phaseDiag (θ ∘ Fin.cast h)) =
      steeringAlignment st sr (phaseDiag θ) := by
  rw [steeringAlignment_phaseDiag, steeringAlignment_phaseDiag]
  exact Fintype.sum_equiv (finCongr h) _ _ fun _ ↦ rfl

/-- General triangle-inequality upper bound on `‖steeringAlignment st sr Φ‖`. -/
theorem norm_steeringAlignment_le {N : ℕ} (st sr : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    ‖steeringAlignment st sr Φ‖ ≤
      ∑ i : Fin N, ∑ j : Fin N, ‖st i‖ * ‖Φ i j‖ * ‖sr j‖ := by
  rw [steeringAlignment_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [norm_mul, norm_star]
  exact le_rfl

/-- Triangle-inequality bound on `‖steeringAlignment st sr Φ‖` for any unimodular diagonal
reflection matrix `Φ`, proved via `InformationTheory.norm_singleReflectChannel_le`. -/
theorem norm_steeringAlignment_le_of_isUnimodularDiag {N : ℕ} (st sr : Fin N → ℂ)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : InformationTheory.IsUnimodularDiag Φ) :
    ‖steeringAlignment st sr Φ‖ ≤ ∑ n : Fin N, ‖st n‖ * ‖sr n‖ := by
  rw [steeringAlignment_eq_singleReflectChannel st sr hΦ]
  simpa using InformationTheory.norm_singleReflectChannel_le 0 st sr hΦ

/-- Triangle-inequality bound on `‖steeringAlignment st sr (phaseDiag θ)‖`. -/
theorem norm_steeringAlignment_phaseDiag_le {N : ℕ} (st sr : Fin N → ℂ)
    (θ : Fin N → ℝ) :
    ‖steeringAlignment st sr (phaseDiag θ)‖ ≤ ∑ n : Fin N, ‖st n‖ * ‖sr n‖ :=
  norm_steeringAlignment_le_of_isUnimodularDiag st sr (isUnimodularDiag_phaseDiag θ)

/-- Unit-modulus steering vectors yield `‖steeringAlignment st sr (phaseDiag θ)‖ ≤ N`. -/
theorem norm_steeringAlignment_phaseDiag_le_card {N : ℕ} {st sr : Fin N → ℂ}
    (hst : ∀ n, ‖st n‖ = 1) (hsr : ∀ n, ‖sr n‖ = 1) (θ : Fin N → ℝ) :
    ‖steeringAlignment st sr (phaseDiag θ)‖ ≤ (N : ℝ) := by
  refine (norm_steeringAlignment_phaseDiag_le st sr θ).trans ?_
  simp [hst, hsr]

end Channels

/-! ### Cascaded Channels and End-to-End Identities -/

section CascadedChannels

/-- Forward prefix channel from the BS to IRS `k` (`k = 1, ..., l`), defined recursively
by left-multiplying by `S_{k,k+1} * phaseDiag (θ k)`. Returns `0` for `k = 0`. -/
noncomputable def txPrefixChan (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    (k : ℕ) → Matrix (Fin (nodeDim l Na Np k)) (Fin 1) ℂ
  | 0 => 0
  | 1 => bsToIrsChannel κB dB lam (sIn 1) h01t * Matrix.replicateCol (Fin 1) w
  | k + 2 =>
      irsToIrsChannel κI dI lam (sIn (k + 2)) (sOut (k + 1)) * phaseDiag (θ (k + 1)) *
        txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w (k + 1)

/-- Base case `k = 0` for `txPrefixChan`. -/
@[simp]
theorem txPrefixChan_zero (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w 0 = 0 := by
  rfl

/-- Base case `k = 1` for `txPrefixChan`: `H_{0,1} * w`. -/
@[simp]
theorem txPrefixChan_one (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w 1 =
      bsToIrsChannel κB dB lam (sIn 1) h01t * Matrix.replicateCol (Fin 1) w := by
  rfl

/-- Recursive step for `txPrefixChan` at `k + 1` when `1 ≤ k`. -/
theorem txPrefixChan_succ_of_pos (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w (k + 1) =
      irsToIrsChannel κI dI lam (sIn (k + 1)) (sOut k) * phaseDiag (θ k) *
        txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rfl

/-- Closed-form factorization of `txPrefixChan` at any IRS index `k ≥ 1`. -/
theorem txPrefixChan_eq (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w k =
      ((κB : ℂ) * (κI : ℂ) ^ (k - 1) *
        Complex.exp (-Complex.I * (2 * Real.pi * bsAirsDist dB dI k / lam)) *
        (star h01t ⬝ᵥ w) *
        ∏ i ∈ Finset.Icc 1 (k - 1),
          steeringAlignment (sOut i) (sIn i) (phaseDiag (θ i))) •
        Matrix.replicateCol (Fin 1) (sIn k) := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [txPrefixChan_one, bsToIrsChannel_def, rankOneLoSChannel_def, vecMulVec_star_eq,
        Matrix.smul_mul, Matrix.mul_assoc, mul_one_by_one, smul_smul]
      have hdot :
          ((Matrix.replicateCol (Fin 1) h01t)ᴴ * Matrix.replicateCol (Fin 1) w) 0 0 =
            star h01t ⬝ᵥ w := by
        rw [Matrix.conjTranspose_replicateCol, Matrix.replicateRow_mul_replicateCol_apply]
      rw [hdot]
      simp [bsAirsDist_one]
  | succ k hk ih =>
      rw [txPrefixChan_succ_of_pos κB κI dB dI lam l Na Np M h01t sIn sOut θ w hk, ih,
        irsToIrsChannel_def, rankOneLoSChannel_def, vecMulVec_star_eq, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      have hprod :
          (Matrix.replicateCol (Fin 1) (sIn (k + 1)) * (Matrix.replicateCol (Fin 1) (sOut k))ᴴ) *
              phaseDiag (θ k) * Matrix.replicateCol (Fin 1) (sIn k) =
            steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k)) •
              Matrix.replicateCol (Fin 1) (sIn (k + 1)) := by
        rw [Matrix.mul_assoc (Matrix.replicateCol (Fin 1) (sIn (k + 1))),
          Matrix.mul_assoc (Matrix.replicateCol (Fin 1) (sIn (k + 1))), mul_one_by_one,
          steeringAlignment_def]
      rw [hprod, smul_smul]
      congr 1
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Nat.add_sub_cancel, hIcc, Finset.prod_insert hk_not_mem, bsAirsDist_succ]
      have hexp :
          Complex.exp (-Complex.I * (2 * Real.pi * ((bsAirsDist dB dI k + dI : ℝ) : ℂ) / lam)) =
            Complex.exp (-Complex.I * (2 * Real.pi * dI / lam)) *
              Complex.exp (-Complex.I * (2 * Real.pi * bsAirsDist dB dI k / lam)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hpow : (κI : ℂ) ^ k = (κI : ℂ) ^ (k - 1) * (κI : ℂ) := by
        conv_lhs => rw [← hsub, pow_succ]
      rw [hexp, hpow]
      ring

/-- BS-to-AIRS cascaded channel vector `h_{TA}(l) : Matrix (Fin Na) (Fin 1) ℂ`. -/
noncomputable def txAirsChannel (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    Matrix (Fin Na) (Fin 1) ℂ :=
  (txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w l).submatrix
    (Fin.cast (nodeDim_self l Na Np).symm) id

/-- Definitional unfolding of `txAirsChannel`. -/
theorem txAirsChannel_def (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w =
      (txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w l).submatrix
        (Fin.cast (nodeDim_self l Na Np).symm) id := by
  rfl

/-- Entrywise evaluation of `txAirsChannel`. -/
@[simp]
theorem txAirsChannel_apply (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ)
    (i : Fin Na) (j : Fin 1) :
    txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w i j =
      txPrefixChan κB κI dB dI lam l Na Np M h01t sIn sOut θ w l
        (Fin.cast (nodeDim_self l Na Np).symm i) j := by
  rfl

/-- Closed-form BS-to-AIRS cascaded channel expression for `1 ≤ l`. -/
theorem txAirsChannel_eq (κB κI dB dI lam : ℝ) {l Na Np M : ℕ} (hl : 1 ≤ l)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w =
      ((κB : ℂ) * (κI : ℂ) ^ (l - 1) *
        Complex.exp (-Complex.I * (2 * Real.pi * bsAirsDist dB dI l / lam)) *
        (star h01t ⬝ᵥ w) *
        ∏ k ∈ Finset.Icc 1 (l - 1),
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) •
        Matrix.replicateCol (Fin 1) (sIn l ∘ Fin.cast (nodeDim_self l Na Np).symm) := by
  ext i j
  rw [txAirsChannel_apply,
    txPrefixChan_eq κB κI dB dI lam l Na Np M h01t sIn sOut θ w hl]
  simp [Matrix.replicateCol_apply]

/-- Backward suffix channel from IRS `J - m` to the user (`m = 0, ..., J - l`), defined
recursively by right-multiplying by `phaseDiag (θ (J - m)) * S_{J - (m + 1), J - m}`. -/
noncomputable def rxSuffixChan (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) :
    (m : ℕ) → Matrix (Fin 1) (Fin (nodeDim l Na Np (J - m))) ℂ
  | 0 => irsToUserRow κU dU lam (sOut J)
  | m + 1 =>
      rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ m * phaseDiag (θ (J - m)) *
        irsToIrsChannel κI dI lam (sIn (J - m)) (sOut (J - (m + 1)))

/-- Base case `m = 0` for `rxSuffixChan`: `g_{J, J+1}ᴴ`. -/
@[simp]
theorem rxSuffixChan_zero (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) :
    rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ 0 =
      irsToUserRow κU dU lam (sOut J) := by
  rfl

/-- Recursive step `m + 1` for `rxSuffixChan`. -/
@[simp]
theorem rxSuffixChan_succ (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (m : ℕ) :
    rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ (m + 1) =
      rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ m * phaseDiag (θ (J - m)) *
        irsToIrsChannel κI dI lam (sIn (J - m)) (sOut (J - (m + 1))) := by
  rfl

/-- Closed-form factorization of `rxSuffixChan` at any hop count `m ≤ J`. -/
theorem rxSuffixChan_eq (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ)
    {m : ℕ} (hm : m ≤ J) :
    rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ m =
      ((κI : ℂ) ^ m * (κU : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * (dU + (m : ℝ) * dI) / lam)) *
        ∏ k ∈ Finset.Icc (J - m + 1) J,
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) •
        (Matrix.replicateCol (Fin 1) (sOut (J - m)))ᴴ := by
  induction m with
  | zero =>
      rw [rxSuffixChan_zero, irsToUserRow_def]
      simp
  | succ m ih =>
      have hm_le : m ≤ J := Nat.le_of_succ_le hm
      rw [rxSuffixChan_succ, ih hm_le, irsToIrsChannel_def, rankOneLoSChannel_def,
        vecMulVec_star_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hprod :
          (Matrix.replicateCol (Fin 1) (sOut (J - m)))ᴴ * phaseDiag (θ (J - m)) *
              (Matrix.replicateCol (Fin 1) (sIn (J - m)) *
                (Matrix.replicateCol (Fin 1) (sOut (J - (m + 1))))ᴴ) =
            steeringAlignment (sOut (J - m)) (sIn (J - m)) (phaseDiag (θ (J - m))) •
              (Matrix.replicateCol (Fin 1) (sOut (J - (m + 1))))ᴴ := by
        rw [← Matrix.mul_assoc ((Matrix.replicateCol (Fin 1) (sOut (J - m)))ᴴ * _),
          one_by_one_mul, steeringAlignment_def]
      rw [hprod, smul_smul]
      congr 1
      have hIcc : Finset.Icc (J - (m + 1) + 1) J =
          insert (J - m) (Finset.Icc (J - m + 1) J) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : J - m ∉ Finset.Icc (J - m + 1) J := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert h_not_mem]
      have hexp :
          Complex.exp (-Complex.I * (2 * Real.pi * (dU + ((m + 1 : ℕ) : ℝ) * dI) / lam)) =
            Complex.exp (-Complex.I * (2 * Real.pi * (dU + (m : ℝ) * dI) / lam)) *
              Complex.exp (-Complex.I * (2 * Real.pi * dI / lam)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp, pow_succ]
      ring

/-- AIRS-to-user cascaded row channel vector `h_{AR}(l)ᴴ : Matrix (Fin 1) (Fin Na) ℂ` for
`l ≤ J` (and `0` when `l > J`). -/
noncomputable def airsRxRow (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) :
    Matrix (Fin 1) (Fin Na) ℂ :=
  if hlJ : l ≤ J then
    (rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ (J - l)).submatrix id
      (Fin.cast (by rw [Nat.sub_sub_self hlJ, nodeDim_self]))
  else 0

/-- Definitional unfolding of `airsRxRow`. -/
theorem airsRxRow_def (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) :
    airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ =
      if hlJ : l ≤ J then
        (rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ (J - l)).submatrix id
          (Fin.cast (by rw [Nat.sub_sub_self hlJ, nodeDim_self]))
      else 0 := by
  rfl

/-- Entrywise evaluation of `airsRxRow` when `l ≤ J`. -/
@[simp]
theorem airsRxRow_apply_of_le (κI κU dI dU lam : ℝ) {J l Na Np : ℕ} (hlJ : l ≤ J)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (i : Fin 1) (j : Fin Na) :
    airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ i j =
      rxSuffixChan κI κU dI dU lam J l Na Np sIn sOut θ (J - l) i
        (Fin.cast (by rw [Nat.sub_sub_self hlJ, nodeDim_self]) j) := by
  rw [airsRxRow_def]
  split_ifs
  rfl

/-- Closed-form AIRS-to-user cascaded row channel for `l ≤ J`. Note that the trailing row
steering vector is `(sOut l)ᴴ` (reindexed to `Fin Na`), not `(sOut J)ᴴ`. -/
theorem airsRxRow_eq (κI κU dI dU lam : ℝ) {J l Na Np : ℕ} (hlJ : l ≤ J)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) :
    airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ =
      ((κI : ℂ) ^ (J - l) * (κU : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * airsUserDist dU dI J l / lam)) *
        ∏ k ∈ Finset.Icc (l + 1) J,
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) •
        (Matrix.replicateCol (Fin 1) (sOut l ∘ Fin.cast (nodeDim_self l Na Np).symm))ᴴ := by
  ext i j
  rw [airsRxRow_apply_of_le _ _ _ _ _ hlJ,
    rxSuffixChan_eq κI κU dI dU lam J l Na Np sIn sOut θ (Nat.sub_le J l)]
  have hsub : J - (J - l) = l := Nat.sub_sub_self hlJ
  have hdist : (dU : ℂ) + (((J - l : ℕ) : ℝ) : ℂ) * (dI : ℂ) =
      ((airsUserDist dU dI J l : ℝ) : ℂ) := by
    exact_mod_cast (airsUserDist_eq_add_natSub hlJ).symm
  have hIcc : Finset.Icc (J - (J - l) + 1) J = Finset.Icc (l + 1) J := by
    rw [hsub]
  simp only [Matrix.smul_apply, smul_eq_mul, hIcc]
  rw [hdist]
  congr 1
  generalize_proofs hpf
  rw [Matrix.conjTranspose_replicateCol, Matrix.replicateRow_apply,
    Matrix.conjTranspose_replicateCol, Matrix.replicateRow_apply, Pi.star_apply,
    Pi.star_apply, Function.comp_apply]
  have heq :
      Fin.cast hpf j =
        Fin.cast (congrArg (nodeDim l Na Np) hsub.symm)
          (Fin.cast (nodeDim_self l Na Np).symm j) := by
    ext
    rfl
  rw [heq]
  have hfun : ∀ {a b : ℕ} (h : a = b) (g : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
      (x : Fin (nodeDim l Na Np b)),
      star (g a (Fin.cast (congrArg (nodeDim l Na Np) h.symm) x)) =
        star (g b x) := by
    intro a b h g x
    subst h
    rfl
  exact hfun hsub sOut _

/-- Concrete witness (`J = 2, l = 1, Na = Np = 2`) with genuine physical `upaSteeringVec`
vectors and positive parameters showing that replacing `sOut l` by `sOut J` in `airsRxRow_eq`
yields a distinct row vector. -/
theorem airsRxRow_paperEq_counterexample :
    ∃ (κI κU dI dU lam : ℝ)
      (sIn sOut : (k : ℕ) → Fin (nodeDim 1 2 2 k) → ℂ)
      (θ : (k : ℕ) → Fin (nodeDim 1 2 2 k) → ℝ),
      0 < κI ∧ 0 < κU ∧ 0 < dI ∧ 0 < dU ∧ 0 < lam ∧
      (∀ k : ℕ, ∃ d az el : ℝ, 0 < d ∧ ∀ i : Fin (nodeDim 1 2 2 k),
        sIn k i = upaSteeringVec d lam az el 2 1 (Fin.cast (by simp [nodeDim]) i)) ∧
      (∀ k : ℕ, ∃ d az el : ℝ, 0 < d ∧ ∀ i : Fin (nodeDim 1 2 2 k),
        sOut k i = upaSteeringVec d lam az el 2 1 (Fin.cast (by simp [nodeDim]) i)) ∧
      airsRxRow κI κU dI dU lam 2 1 2 2 sIn sOut θ ≠
        ((κI : ℂ) ^ (2 - 1) * (κU : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * airsUserDist dU dI 2 1 / lam)) *
          ∏ k ∈ Finset.Icc (1 + 1) 2,
            steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) •
          (Matrix.replicateCol (Fin 1)
            (sOut 2 ∘ Fin.cast (nodeDim_of_ne (by decide : (2 : ℕ) ≠ 1)).symm))ᴴ := by
  have hdim : ∀ k : ℕ, nodeDim 1 2 2 k = 2 * 1 := fun k ↦ by
    rw [nodeDim_def]
    split_ifs <;> rfl
  let sIn : (k : ℕ) → Fin (nodeDim 1 2 2 k) → ℂ :=
    fun k i ↦ upaSteeringVec 1 2 (Real.pi / 2) (Real.pi / 2) 2 1 (Fin.cast (hdim k) i)
  let sOut : (k : ℕ) → Fin (nodeDim 1 2 2 k) → ℂ :=
    fun k i ↦
      if k = 1 then upaSteeringVec 1 2 0 (Real.pi / 2) 2 1 (Fin.cast (hdim k) i)
      else upaSteeringVec 1 2 (Real.pi / 2) (Real.pi / 2) 2 1 (Fin.cast (hdim k) i)
  let θ : (k : ℕ) → Fin (nodeDim 1 2 2 k) → ℝ := fun _ _ ↦ 0
  refine ⟨1, 1, 1, 1, 2, sIn, sOut, θ,
    one_pos, one_pos, one_pos, one_pos, two_pos, ?_, ?_, ?_⟩
  · intro k
    exact ⟨1, Real.pi / 2, Real.pi / 2, one_pos, fun i ↦ rfl⟩
  · intro k
    by_cases hk : k = 1
    · refine ⟨1, 0, Real.pi / 2, one_pos, fun i ↦ ?_⟩
      simp [sOut, hk]
    · refine ⟨1, Real.pi / 2, Real.pi / 2, one_pos, fun i ↦ ?_⟩
      simp [sOut, hk]
  · intro h_eq
    have hentry := congr_arg (fun M : Matrix (Fin 1) (Fin 2) ℂ ↦ M 0 1) h_eq
    rw [airsRxRow_eq 1 1 1 1 2 (by decide : 1 ≤ 2) sIn sOut θ] at hentry
    have hIcc : Finset.Icc (1 + 1) 2 = {2} := by decide
    have hexp : Complex.exp
        (-Complex.I * (2 * Real.pi * ((airsUserDist 1 1 2 1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ))) =
          1 := by
      have hd : airsUserDist 1 1 2 1 = (2 : ℝ) := by
        rw [airsUserDist_def]
        norm_num
      rw [hd]
      have harg : -Complex.I * (2 * Real.pi * ((2 : ℝ) : ℂ) / ((2 : ℝ) : ℂ)) =
          -(((2 : ℕ) : ℂ) * (Real.pi * Complex.I)) := by
        push_cast
        ring
      rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      norm_num
    have hupa00 : ∀ k : Fin (2 * 1),
        upaSteeringVec 1 2 (Real.pi / 2) (Real.pi / 2) 2 1 k = 1 := by
      intro k
      rw [← finProdFinEquiv.apply_symm_apply k, upaSteeringVec_finProdFinEquiv]
      simp [Real.cos_pi_div_two]
    have hsIn2 : ∀ i : Fin (nodeDim 1 2 2 2), sIn 2 i = 1 := fun i ↦ hupa00 _
    have hsOut2 : ∀ i : Fin (nodeDim 1 2 2 2), sOut 2 i = 1 := fun i ↦ by
      change (if (2 : ℕ) = 1 then _
        else upaSteeringVec 1 2 (Real.pi / 2) (Real.pi / 2) 2 1 (Fin.cast (hdim 2) i)) = 1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hupa00]
    have hA2 : steeringAlignment (sOut 2) (sIn 2) (phaseDiag (θ 2)) = 2 := by
      rw [steeringAlignment_phaseDiag]
      simp [θ, hsIn2, hsOut2]
    have hsOut1_at_1 :
        sOut 1 (Fin.cast (nodeDim_self 1 2 2).symm (1 : Fin 2)) = -1 := by
      have hcast :
          Fin.cast (hdim 1) (Fin.cast (nodeDim_self 1 2 2).symm (1 : Fin 2)) =
            finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) := by
        ext
        simp [finProdFinEquiv]
      have hs :
          sOut 1 (Fin.cast (nodeDim_self 1 2 2).symm (1 : Fin 2)) =
            upaSteeringVec 1 2 0 (Real.pi / 2) 2 1
              (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) := by
        change (if (1 : ℕ) = 1 then
            upaSteeringVec 1 2 0 (Real.pi / 2) 2 1
              (Fin.cast (hdim 1) (Fin.cast (nodeDim_self 1 2 2).symm (1 : Fin 2)))
            else upaSteeringVec 1 2 (Real.pi / 2) (Real.pi / 2) 2 1
              (Fin.cast (hdim 1) (Fin.cast (nodeDim_self 1 2 2).symm (1 : Fin 2)))) = _
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcast]
      rw [hs, upaSteeringVec_finProdFinEquiv, InformationTheory.steeringVector_apply,
        InformationTheory.steeringVector_apply]
      simp only [Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, Fin.val_one,
        Fin.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Complex.ofReal_zero,
        Complex.exp_zero]
      have hexp1 :
          -Complex.I * (Real.pi : ℂ) * ((2 / 2 : ℝ) : ℂ) =
            -((Real.pi : ℂ) * Complex.I) := by
        norm_num [mul_comm]
      rw [hexp1, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simp only [hIcc, Finset.prod_singleton, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_replicateCol, Matrix.replicateRow_apply, Pi.star_apply,
      Function.comp_apply] at hentry
    rw [hsOut1_at_1, hsOut2 _, hexp, hA2] at hentry
    norm_num at hentry

/-- End-to-end scalar channel `h_{AR}(l)ᴴ * phaseDiag φ * h_{TA}(l)` at `(0, 0)` for an
arbitrary AIRS phase vector `φ : Fin Na → ℝ`. -/
theorem endToEndScalar_eq_of_phase (κB κI κU dB dI dU lam : ℝ)
    {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (φ : Fin Na → ℝ) :
    (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ * phaseDiag φ *
      txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0 =
      (κB : ℂ) * (κI : ℂ) ^ (J - 1) * (κU : ℂ) *
        Complex.exp (-Complex.I *
          (2 * Real.pi * (bsAirsDist dB dI l + airsUserDist dU dI J l) / lam)) *
        (star h01t ⬝ᵥ w) *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) *
        steeringAlignment (sOut l ∘ Fin.cast (nodeDim_self l Na Np).symm)
          (sIn l ∘ Fin.cast (nodeDim_self l Na Np).symm) (phaseDiag φ) *
        (∏ k ∈ Finset.Icc (l + 1) J,
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) := by
  rw [airsRxRow_eq _ _ _ _ _ hlJ, txAirsChannel_eq _ _ _ _ _ hl, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul,
    ← steeringAlignment_def]
  have hpow : (κI : ℂ) ^ (J - l) * (κI : ℂ) ^ (l - 1) = (κI : ℂ) ^ (J - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hexp :
      Complex.exp (-Complex.I * (2 * Real.pi * airsUserDist dU dI J l / lam)) *
          Complex.exp (-Complex.I * (2 * Real.pi * bsAirsDist dB dI l / lam)) =
        Complex.exp (-Complex.I *
          (2 * Real.pi * (bsAirsDist dB dI l + airsUserDist dU dI J l) / lam)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = ((κI : ℂ) ^ (J - l) * (κI : ℂ) ^ (l - 1)) * (κB : ℂ) * (κU : ℂ) *
        (Complex.exp (-Complex.I * (2 * Real.pi * airsUserDist dU dI J l / lam)) *
          Complex.exp (-Complex.I * (2 * Real.pi * bsAirsDist dB dI l / lam))) *
        (star h01t ⬝ᵥ w) *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) *
        steeringAlignment (sOut l ∘ Fin.cast (nodeDim_self l Na Np).symm)
          (sIn l ∘ Fin.cast (nodeDim_self l Na Np).symm) (phaseDiag φ) *
        (∏ k ∈ Finset.Icc (l + 1) J,
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) := by ring
    _ = _ := by rw [hpow, hexp]; ring

/-- End-to-end scalar channel `h_{AR}(l)ᴴ * Φ_l * h_{TA}(l)` at `(0, 0)` using the active
IRS phase slice `θ l`. -/
theorem endToEndScalar_eq (κB κI κU dB dI dU lam : ℝ)
    {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0 =
      (κB : ℂ) * (κI : ℂ) ^ (J - 1) * (κU : ℂ) *
        Complex.exp (-Complex.I *
          (2 * Real.pi * (bsAirsDist dB dI l + airsUserDist dU dI J l) / lam)) *
        (star h01t ⬝ᵥ w) *
        ∏ k ∈ Finset.Icc 1 J, steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k)) := by
  rw [endToEndScalar_eq_of_phase _ _ _ _ _ _ _ hl hlJ, steeringAlignment_comp_finCast]
  have hsplit : Finset.Icc 1 J =
      insert l (Finset.Icc 1 (l - 1) ∪ Finset.Icc (l + 1) J) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hl_not_union : l ∉ Finset.Icc 1 (l - 1) ∪ Finset.Icc (l + 1) J := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (l - 1)) (Finset.Icc (l + 1) J) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hprod :
      (∏ k ∈ Finset.Icc 1 (l - 1),
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) *
        steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l)) *
        (∏ k ∈ Finset.Icc (l + 1) J,
          steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) =
        ∏ k ∈ Finset.Icc 1 J, steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k)) := by
    rw [hsplit, Finset.prod_insert hl_not_union, Finset.prod_union hdisj]
    ring
  rw [mul_assoc _ _ (∏ k ∈ Finset.Icc (l + 1) J, _),
    mul_assoc _ (∏ k ∈ Finset.Icc 1 (l - 1), _) _, ← mul_assoc (∏ k ∈ Finset.Icc 1 (l - 1), _),
    hprod]

/-- Squared modulus of the end-to-end scalar channel for an arbitrary AIRS phase vector
`φ : Fin Na → ℝ`. -/
theorem norm_endToEndScalar_sq_of_phase (κB κI κU dB dI dU lam : ℝ)
    {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (φ : Fin Na → ℝ) :
    ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ * phaseDiag φ *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2 =
      κB ^ 2 * κI ^ (2 * (J - 1)) * κU ^ 2 * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) *
        ‖steeringAlignment (sOut l ∘ Fin.cast (nodeDim_self l Na Np).symm)
          (sIn l ∘ Fin.cast (nodeDim_self l Na Np).symm) (phaseDiag φ)‖ ^ 2 *
        (∏ k ∈ Finset.Icc (l + 1) J,
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) := by
  rw [endToEndScalar_eq_of_phase _ _ _ _ _ _ _ hl hlJ]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_pow]
  rw [sq_abs, sq_abs, ← Complex.ofReal_add, norm_exp_neg_I_mul_two_pi_div _ lam, one_pow,
    mul_one, ← pow_mul, mul_comm (J - 1) 2, pow_mul, sq_abs, ← pow_mul, Finset.prod_pow,
    Finset.prod_pow]

/-- Squared modulus of the end-to-end scalar channel `h_{AR}(l)ᴴ * Φ_l * h_{TA}(l)`. -/
theorem norm_endToEndScalar_sq (κB κI κU dB dI dU lam : ℝ)
    {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2 =
      κB ^ 2 * κI ^ (2 * (J - 1)) * κU ^ 2 * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        ∏ k ∈ Finset.Icc 1 J,
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 := by
  rw [endToEndScalar_eq _ _ _ _ _ _ _ hl hlJ]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_pow]
  rw [sq_abs, sq_abs, ← Complex.ofReal_add, norm_exp_neg_I_mul_two_pi_div _ lam, one_pow,
    mul_one, ← pow_mul, mul_comm (J - 1) 2, pow_mul, sq_abs, ← pow_mul, Finset.prod_pow]

/-- Every AIRS element experiences the same incident signal power
`κB ^ 2 * κI ^ (2 * (l - 1)) * ‖h_{0,1,t}ᴴ w‖ ^ 2 * ∏ k=1^{l-1} ‖A_k‖ ^ 2`. -/
theorem txAirsChannel_entry_normSq_eq (κB κI dB dI lam : ℝ) {l Na Np M : ℕ} (hl : 1 ≤ l)
    (h01t : Fin M → ℂ) {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ m, ‖sIn l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (i : Fin Na) :
    ‖txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w i 0‖ ^ 2 =
      κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        ∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 := by
  rw [txAirsChannel_eq _ _ _ _ _ hl, Matrix.smul_apply, smul_eq_mul,
    Matrix.replicateCol_apply, Function.comp_apply, norm_mul, hsIn _, mul_one]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_pow]
  rw [sq_abs, norm_exp_neg_I_mul_two_pi_div (bsAirsDist dB dI l) lam, one_pow, mul_one,
    ← pow_mul, mul_comm (l - 1) 2, pow_mul, sq_abs, ← pow_mul, Finset.prod_pow]

/-- Corollary: all AIRS elements receive equal incident signal power. -/
theorem txAirsChannel_entry_normSq_const (κB κI dB dI lam : ℝ) {l Na Np M : ℕ} (hl : 1 ≤ l)
    (h01t : Fin M → ℂ) {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ m, ‖sIn l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (i j : Fin Na) :
    ‖txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w i 0‖ ^ 2 =
      ‖txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w j 0‖ ^ 2 := by
  rw [txAirsChannel_entry_normSq_eq _ _ _ _ _ hl h01t hsIn θ w i,
    txAirsChannel_entry_normSq_eq _ _ _ _ _ hl h01t hsIn θ w j]

/-- Multiplying `airsRxRow` on the right by a unitary diagonal phase matrix `phaseDiag φ`
preserves its squared Euclidean norm. -/
theorem airsRxRow_mul_phaseDiag_normSq_eq (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (φ : Fin Na → ℝ) :
    ∑ n : Fin Na,
        ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ * phaseDiag φ) 0 n‖ ^ 2 =
      ∑ n : Fin Na, ‖airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ 0 n‖ ^ 2 := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single n]
  · rw [phaseDiag_apply_same, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  · intro k _ hkn
    rw [phaseDiag_apply_ne _ hkn, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Squared Euclidean norm of `airsRxRow` when `l ≤ J` and `sOut l` has unit-modulus
entries. -/
theorem airsRxRow_normSq_eq (κI κU dI dU lam : ℝ) {J l Na Np : ℕ} (hlJ : l ≤ J)
    (sIn : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    {sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ} (hsOut : ∀ m, ‖sOut l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) :
    ∑ n : Fin Na, ‖airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ 0 n‖ ^ 2 =
      (Na : ℝ) * κI ^ (2 * (J - l)) * κU ^ 2 *
        ∏ k ∈ Finset.Icc (l + 1) J,
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 := by
  rw [airsRxRow_eq _ _ _ _ _ hlJ]
  have hterm :
      ∀ n : Fin Na,
        ‖(((κI : ℂ) ^ (J - l) * (κU : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * airsUserDist dU dI J l / lam)) *
          ∏ k ∈ Finset.Icc (l + 1) J,
            steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))) •
          (Matrix.replicateCol (Fin 1)
            (sOut l ∘ Fin.cast (nodeDim_self l Na Np).symm))ᴴ) 0 n‖ ^ 2 =
          κI ^ (2 * (J - l)) * κU ^ 2 *
            ∏ k ∈ Finset.Icc (l + 1) J,
              ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 := by
    intro n
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_replicateCol,
      Matrix.replicateRow_apply, Pi.star_apply, Function.comp_apply, norm_mul, norm_star,
      hsOut _, mul_one]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_pow]
    rw [sq_abs, norm_exp_neg_I_mul_two_pi_div (airsUserDist dU dI J l) lam, one_pow, mul_one,
      ← pow_mul, mul_comm (J - l) 2, pow_mul, sq_abs, ← pow_mul, Finset.prod_pow]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end CascadedChannels

end Papers.arxiv_2301_05469
