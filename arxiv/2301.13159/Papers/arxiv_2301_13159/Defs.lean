module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Core Definitions for Constant Block Jacobi Temporal Network Supra-Laplacians

Core definitions and definitional simp lemmas for Section 2 of Kuncheva and
Kounchev (`arXiv:2301.13159v1`) inside `Papers.arxiv_2301_13159`. All theorems are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix

section PeriodicBlockJacobi

variable {V R : Type*} [AddZeroClass R]

/-- The `T × T` periodic constant block Jacobi matrix on `Fin T × V` with diagonal block `B` and
nearest-neighbour periodic off-diagonal blocks `C`. -/
@[expose] def periodicBlockJacobi (T : ℕ) [NeZero T] (B C : Matrix V V R) :
    Matrix (Fin T × V) (Fin T × V) R :=
  Matrix.of fun q r ↦
    (if r.1 = q.1 then B q.2 r.2 else 0) + (if r.1 = q.1 - 1 then C q.2 r.2 else 0) +
      (if r.1 = q.1 + 1 then C q.2 r.2 else 0)

theorem periodicBlockJacobi_def (T : ℕ) [NeZero T] (B C : Matrix V V R) :
    periodicBlockJacobi T B C =
      Matrix.of fun q r ↦
        (if r.1 = q.1 then B q.2 r.2 else 0) + (if r.1 = q.1 - 1 then C q.2 r.2 else 0) +
          (if r.1 = q.1 + 1 then C q.2 r.2 else 0) := rfl

@[simp, grind =] theorem periodicBlockJacobi_apply (T : ℕ) [NeZero T] (B C : Matrix V V R)
    (q r : Fin T × V) :
    periodicBlockJacobi T B C q r =
      (if r.1 = q.1 then B q.2 r.2 else 0) + (if r.1 = q.1 - 1 then C q.2 r.2 else 0) +
        (if r.1 = q.1 + 1 then C q.2 r.2 else 0) := rfl

/-- The `k`-th discrete Fourier fiber matrix `B + 2 cos(k · 2π / T) • C`. -/
@[expose] noncomputable def jacobiFiber (T : ℕ) (B C : Matrix V V ℝ) (k : Fin T) :
    Matrix V V ℝ :=
  B + (2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ)))) • C

theorem jacobiFiber_def (T : ℕ) (B C : Matrix V V ℝ) (k : Fin T) :
    jacobiFiber T B C k = B + (2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ)))) • C := rfl

@[simp, grind =] theorem jacobiFiber_apply (T : ℕ) (B C : Matrix V V ℝ) (k : Fin T)
    (u v : V) :
    jacobiFiber T B C k u v =
      B u v + 2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) * C u v := rfl

end PeriodicBlockJacobi

section MultilayerSupraLaplacian

variable {T : ℕ} {V : Type*}

/-- Diagonal inter-layer weights `ω : Fin T → Fin T → V → ℝ` form an ordinal coupling when
non-neighbouring time layers carry zero coupling weights. -/
@[expose] def IsOrdinalCoupling (ω : Fin T → Fin T → V → ℝ) : Prop :=
  ∀ t p : Fin T, (t : ℕ) + 1 ≠ (p : ℕ) → (p : ℕ) + 1 ≠ (t : ℕ) → ω t p = 0

@[simp, grind =] theorem isOrdinalCoupling_iff (ω : Fin T → Fin T → V → ℝ) :
    IsOrdinalCoupling ω ↔
      ∀ t p : Fin T, (t : ℕ) + 1 ≠ (p : ℕ) → (p : ℕ) + 1 ≠ (t : ℕ) → ω t p = 0 := Iff.rfl

/-- Multilayer vertex degree `𝔡_i^t = d_i^t + ∑_{p ≠ t} ω_i^{t,p}` of node `i` in time layer `t`. -/
@[expose] def supraDeg [Fintype V] (G : Fin T → SimpleGraph V) [∀ t, DecidableRel (G t).Adj]
    (ω : Fin T → Fin T → V → ℝ) (t : Fin T) (i : V) : ℝ :=
  (G t).degree i + ∑ p ∈ Finset.univ.erase t, ω t p i

theorem supraDeg_def [Fintype V] (G : Fin T → SimpleGraph V) [∀ t, DecidableRel (G t).Adj]
    (ω : Fin T → Fin T → V → ℝ) (t : Fin T) (i : V) :
    supraDeg G ω t i = (G t).degree i + ∑ p ∈ Finset.univ.erase t, ω t p i := rfl

@[simp, grind =] theorem supraDeg_zero [Fintype V] (G : Fin T → SimpleGraph V)
    [∀ t, DecidableRel (G t).Adj] (t : Fin T) (i : V) :
    supraDeg G 0 t i = (G t).degree i := by
  simp [supraDeg_def]

variable [DecidableEq V] (G : Fin T → SimpleGraph V) [∀ t, DecidableRel (G t).Adj]

/-- Supra-adjacency matrix `𝒜` of a `T`-layer temporal network `G` with diagonal inter-layer
coupling weights `ω`. -/
@[expose] def supraAdjMatrix (ω : Fin T → Fin T → V → ℝ) : Matrix (Fin T × V) (Fin T × V) ℝ :=
  Matrix.of fun q r ↦
    if q.1 = r.1 then (G q.1).adjMatrix ℝ q.2 r.2 else Matrix.diagonal (ω q.1 r.1) q.2 r.2

theorem supraAdjMatrix_def (ω : Fin T → Fin T → V → ℝ) :
    supraAdjMatrix G ω =
      Matrix.of fun q r ↦
        if q.1 = r.1 then (G q.1).adjMatrix ℝ q.2 r.2
        else Matrix.diagonal (ω q.1 r.1) q.2 r.2 := rfl

@[simp, grind =] theorem supraAdjMatrix_apply_same_layer (ω : Fin T → Fin T → V → ℝ) (t : Fin T)
    (u v : V) : supraAdjMatrix G ω (t, u) (t, v) = (G t).adjMatrix ℝ u v := by
  simp [supraAdjMatrix_def]

theorem supraAdjMatrix_apply_diff_layer (ω : Fin T → Fin T → V → ℝ) {t p : Fin T} (htp : t ≠ p)
    (u v : V) : supraAdjMatrix G ω (t, u) (p, v) = Matrix.diagonal (ω t p) u v := by
  simp [supraAdjMatrix_def, htp]

@[simp, grind =] theorem supraAdjMatrix_apply_diff_layer_self (ω : Fin T → Fin T → V → ℝ)
    {t p : Fin T} (htp : t ≠ p) (u : V) : supraAdjMatrix G ω (t, u) (p, u) = ω t p u := by
  simp [supraAdjMatrix_def, htp]

@[simp, grind =] theorem supraAdjMatrix_apply_diff_layer_of_ne (ω : Fin T → Fin T → V → ℝ)
    {t p : Fin T} (htp : t ≠ p) {u v : V} (huv : u ≠ v) :
    supraAdjMatrix G ω (t, u) (p, v) = 0 := by simp [supraAdjMatrix_def, htp, huv]

variable [Fintype V]

/-- Diagonal multilayer degree matrix `𝒟`. -/
@[expose] def supraDegMatrix (ω : Fin T → Fin T → V → ℝ) : Matrix (Fin T × V) (Fin T × V) ℝ :=
  Matrix.diagonal fun q ↦ supraDeg G ω q.1 q.2

theorem supraDegMatrix_def (ω : Fin T → Fin T → V → ℝ) :
    supraDegMatrix G ω = Matrix.diagonal fun q ↦ supraDeg G ω q.1 q.2 := rfl

@[simp, grind =] theorem supraDegMatrix_apply_self (ω : Fin T → Fin T → V → ℝ) (q : Fin T × V) :
    supraDegMatrix G ω q q = supraDeg G ω q.1 q.2 := by simp [supraDegMatrix]

@[simp, grind =] theorem supraDegMatrix_apply_of_ne (ω : Fin T → Fin T → V → ℝ) {q r : Fin T × V}
    (h : q ≠ r) : supraDegMatrix G ω q r = 0 := by simp [supraDegMatrix, h]

@[simp, grind =] theorem supraDegMatrix_mulVec_apply (ω : Fin T → Fin T → V → ℝ)
    (x : Fin T × V → ℝ) (q : Fin T × V) :
    (supraDegMatrix G ω *ᵥ x) q = supraDeg G ω q.1 q.2 * x q := by
  rw [supraDegMatrix, Matrix.mulVec_diagonal]

/-- Diagonal square-root multilayer degree matrix `𝒟^{1/2}`. -/
@[expose] noncomputable def sqrtSupraDegMatrix (ω : Fin T → Fin T → V → ℝ) :
    Matrix (Fin T × V) (Fin T × V) ℝ :=
  Matrix.diagonal fun q ↦ Real.sqrt (supraDeg G ω q.1 q.2)

theorem sqrtSupraDegMatrix_def (ω : Fin T → Fin T → V → ℝ) :
    sqrtSupraDegMatrix G ω = Matrix.diagonal fun q ↦ Real.sqrt (supraDeg G ω q.1 q.2) := rfl

@[simp, grind =] theorem sqrtSupraDegMatrix_apply_self (ω : Fin T → Fin T → V → ℝ)
    (q : Fin T × V) : sqrtSupraDegMatrix G ω q q = Real.sqrt (supraDeg G ω q.1 q.2) := by
  simp [sqrtSupraDegMatrix]

@[simp, grind =] theorem sqrtSupraDegMatrix_apply_of_ne (ω : Fin T → Fin T → V → ℝ)
    {q r : Fin T × V} (h : q ≠ r) : sqrtSupraDegMatrix G ω q r = 0 := by
  simp [sqrtSupraDegMatrix, h]

@[simp, grind =] theorem sqrtSupraDegMatrix_mulVec_apply (ω : Fin T → Fin T → V → ℝ)
    (x : Fin T × V → ℝ) (q : Fin T × V) :
    (sqrtSupraDegMatrix G ω *ᵥ x) q = Real.sqrt (supraDeg G ω q.1 q.2) * x q := by
  rw [sqrtSupraDegMatrix, Matrix.mulVec_diagonal]

/-- Diagonal inverse square-root multilayer degree matrix `𝒟^{-1/2}`. -/
@[expose] noncomputable def invSqrtSupraDegMatrix (ω : Fin T → Fin T → V → ℝ) :
    Matrix (Fin T × V) (Fin T × V) ℝ :=
  Matrix.diagonal fun q ↦ (Real.sqrt (supraDeg G ω q.1 q.2))⁻¹

theorem invSqrtSupraDegMatrix_def (ω : Fin T → Fin T → V → ℝ) :
    invSqrtSupraDegMatrix G ω =
      Matrix.diagonal fun q ↦ (Real.sqrt (supraDeg G ω q.1 q.2))⁻¹ := rfl

@[simp, grind =] theorem invSqrtSupraDegMatrix_apply_self (ω : Fin T → Fin T → V → ℝ)
    (q : Fin T × V) : invSqrtSupraDegMatrix G ω q q = (Real.sqrt (supraDeg G ω q.1 q.2))⁻¹ := by
  simp [invSqrtSupraDegMatrix]

@[simp, grind =] theorem invSqrtSupraDegMatrix_apply_of_ne (ω : Fin T → Fin T → V → ℝ)
    {q r : Fin T × V} (h : q ≠ r) : invSqrtSupraDegMatrix G ω q r = 0 := by
  simp [invSqrtSupraDegMatrix, h]

@[simp, grind =] theorem invSqrtSupraDegMatrix_mulVec_apply (ω : Fin T → Fin T → V → ℝ)
    (x : Fin T × V → ℝ) (q : Fin T × V) :
    (invSqrtSupraDegMatrix G ω *ᵥ x) q = (Real.sqrt (supraDeg G ω q.1 q.2))⁻¹ * x q := by
  rw [invSqrtSupraDegMatrix, Matrix.mulVec_diagonal]

/-- Normalized supra-Laplacian `ℒ = 𝒟^{-1/2} (𝒟 - 𝒜) 𝒟^{-1/2}`. -/
@[expose] noncomputable def supraNormLapMatrix (ω : Fin T → Fin T → V → ℝ) :
    Matrix (Fin T × V) (Fin T × V) ℝ :=
  invSqrtSupraDegMatrix G ω * (supraDegMatrix G ω - supraAdjMatrix G ω) *
    invSqrtSupraDegMatrix G ω

theorem supraNormLapMatrix_def (ω : Fin T → Fin T → V → ℝ) :
    supraNormLapMatrix G ω =
      invSqrtSupraDegMatrix G ω * (supraDegMatrix G ω - supraAdjMatrix G ω) *
        invSqrtSupraDegMatrix G ω := rfl

/-- Zero-padded `t`-th layer nullvector `V^t : Fin T × V → ℝ`. -/
@[expose] noncomputable def layerZeroVec (t : Fin T) : Fin T × V → ℝ :=
  fun q ↦ if q.1 = t then ((G t).sqrtDegMatrix *ᵥ 1) q.2 else 0

theorem layerZeroVec_def (t : Fin T) :
    layerZeroVec G t = fun q ↦ if q.1 = t then ((G t).sqrtDegMatrix *ᵥ 1) q.2 else 0 := rfl

@[simp, grind =] theorem layerZeroVec_apply_same (t : Fin T) (u : V) :
    layerZeroVec G t (t, u) = Real.sqrt ((G t).degree u) := by simp [layerZeroVec_def]

@[simp, grind =] theorem layerZeroVec_apply_of_ne (t : Fin T) {p : Fin T} (hp : p ≠ t) (u : V) :
    layerZeroVec G t (p, u) = 0 := by simp [layerZeroVec_def, hp]

end MultilayerSupraLaplacian

section ConstantBlockJacobi

/-- Uniform periodic nearest-neighbour inter-layer coupling with weight `ω`. -/
@[expose] def periodicConstCoupling {V : Type*} (T : ℕ) [NeZero T] (ω : ℝ) :
    Fin T → Fin T → V → ℝ :=
  fun t p _ ↦ if p ≠ t ∧ (p = t - 1 ∨ p = t + 1) then ω else 0

theorem periodicConstCoupling_def {V : Type*} (T : ℕ) [NeZero T] (ω : ℝ) :
    periodicConstCoupling (V := V) T ω =
      fun t p _ ↦ if p ≠ t ∧ (p = t - 1 ∨ p = t + 1) then ω else 0 := rfl

@[simp, grind =] theorem periodicConstCoupling_apply {V : Type*} (T : ℕ) [NeZero T] (ω : ℝ)
    (t p : Fin T) (i : V) :
    periodicConstCoupling T ω t p i = if p ≠ t ∧ (p = t - 1 ∨ p = t + 1) then ω else 0 := rfl

section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `T × T` periodic constant block Jacobi supra-adjacency matrix `𝒜` on `Fin T × V`. -/
@[expose] noncomputable def constBlockJacobiSupraAdj (T : ℕ) [NeZero T] (ω : ℝ) :
    Matrix (Fin T × V) (Fin T × V) ℝ :=
  periodicBlockJacobi T (G.adjMatrix ℝ) (Matrix.diagonal fun _ : V ↦ ω)

theorem constBlockJacobiSupraAdj_def (T : ℕ) [NeZero T] (ω : ℝ) :
    constBlockJacobiSupraAdj G T ω =
      periodicBlockJacobi T (G.adjMatrix ℝ) (Matrix.diagonal fun _ : V ↦ ω) := rfl

end

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Perturbed vertex degree `d_i + 2ω` in the constant block Jacobi model. -/
@[expose] def perturbedDeg (ω : ℝ) (i : V) : ℝ := (G.degree i : ℝ) + 2 * ω

theorem perturbedDeg_def (ω : ℝ) (i : V) :
    perturbedDeg G ω i = (G.degree i : ℝ) + 2 * ω := rfl

@[simp, grind =] theorem perturbedDeg_zero (i : V) : perturbedDeg G 0 i = G.degree i := by
  simp [perturbedDeg]

variable [DecidableEq V]

/-- Diagonal square-root perturbed degree matrix `(D + 2ω I)^{1/2}`. -/
@[expose] noncomputable def sqrtPerturbedDegMatrix (ω : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (perturbedDeg G ω i)

theorem sqrtPerturbedDegMatrix_def (ω : ℝ) :
    sqrtPerturbedDegMatrix G ω = Matrix.diagonal fun i ↦ Real.sqrt (perturbedDeg G ω i) := rfl

@[simp, grind =] theorem sqrtPerturbedDegMatrix_apply_self (ω : ℝ) (i : V) :
    sqrtPerturbedDegMatrix G ω i i = Real.sqrt (perturbedDeg G ω i) := by
  simp [sqrtPerturbedDegMatrix]

@[simp, grind =] theorem sqrtPerturbedDegMatrix_apply_of_ne (ω : ℝ) {i j : V} (h : i ≠ j) :
    sqrtPerturbedDegMatrix G ω i j = 0 := by simp [sqrtPerturbedDegMatrix, h]

@[simp, grind =] theorem sqrtPerturbedDegMatrix_mulVec_apply (ω : ℝ) (x : V → ℝ) (i : V) :
    (sqrtPerturbedDegMatrix G ω *ᵥ x) i = Real.sqrt (perturbedDeg G ω i) * x i := by
  rw [sqrtPerturbedDegMatrix, Matrix.mulVec_diagonal]

/-- Diagonal inverse square-root perturbed degree matrix `(D + 2ω I)^{-1/2}`. -/
@[expose] noncomputable def invSqrtPerturbedDegMatrix (ω : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (perturbedDeg G ω i))⁻¹

theorem invSqrtPerturbedDegMatrix_def (ω : ℝ) :
    invSqrtPerturbedDegMatrix G ω =
      Matrix.diagonal fun i ↦ (Real.sqrt (perturbedDeg G ω i))⁻¹ := rfl

@[simp, grind =] theorem invSqrtPerturbedDegMatrix_apply_self (ω : ℝ) (i : V) :
    invSqrtPerturbedDegMatrix G ω i i = (Real.sqrt (perturbedDeg G ω i))⁻¹ := by
  simp [invSqrtPerturbedDegMatrix]

@[simp, grind =] theorem invSqrtPerturbedDegMatrix_apply_of_ne (ω : ℝ) {i j : V} (h : i ≠ j) :
    invSqrtPerturbedDegMatrix G ω i j = 0 := by simp [invSqrtPerturbedDegMatrix, h]

@[simp, grind =] theorem invSqrtPerturbedDegMatrix_mulVec_apply (ω : ℝ) (x : V → ℝ) (i : V) :
    (invSqrtPerturbedDegMatrix G ω *ᵥ x) i = (Real.sqrt (perturbedDeg G ω i))⁻¹ * x i := by
  rw [invSqrtPerturbedDegMatrix, Matrix.mulVec_diagonal]

/-- Diagonal block `L̃ = (D + 2ω I)^{-1/2} ((D + 2ω I) - A) (D + 2ω I)^{-1/2}`. -/
@[expose] noncomputable def jacobiDiagBlock (ω : ℝ) : Matrix V V ℝ :=
  invSqrtPerturbedDegMatrix G ω * (Matrix.diagonal (perturbedDeg G ω) - G.adjMatrix ℝ) *
    invSqrtPerturbedDegMatrix G ω

theorem jacobiDiagBlock_def (ω : ℝ) :
    jacobiDiagBlock G ω =
      invSqrtPerturbedDegMatrix G ω * (Matrix.diagonal (perturbedDeg G ω) - G.adjMatrix ℝ) *
        invSqrtPerturbedDegMatrix G ω := rfl

/-- Off-diagonal nearest-neighbour coupling block `L̃_W = -ω (D + 2ω I)^{-1}`. -/
@[expose] noncomputable def jacobiOffDiagBlock (ω : ℝ) : Matrix V V ℝ :=
  (-ω) • Matrix.diagonal fun i ↦ (perturbedDeg G ω i)⁻¹

theorem jacobiOffDiagBlock_def (ω : ℝ) :
    jacobiOffDiagBlock G ω = (-ω) • Matrix.diagonal fun i ↦ (perturbedDeg G ω i)⁻¹ := rfl

@[simp, grind =] theorem jacobiOffDiagBlock_apply_self (ω : ℝ) (i : V) :
    jacobiOffDiagBlock G ω i i = -ω * (perturbedDeg G ω i)⁻¹ := by simp [jacobiOffDiagBlock]

@[simp, grind =] theorem jacobiOffDiagBlock_apply_of_ne (ω : ℝ) {i j : V} (h : i ≠ j) :
    jacobiOffDiagBlock G ω i j = 0 := by simp [jacobiOffDiagBlock, h]

@[simp, grind =] theorem jacobiOffDiagBlock_mulVec_apply (ω : ℝ) (x : V → ℝ) (i : V) :
    (jacobiOffDiagBlock G ω *ᵥ x) i = -ω * (perturbedDeg G ω i)⁻¹ * x i := by
  rw [jacobiOffDiagBlock, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
    smul_eq_mul, mul_assoc]

/-- The `T × T` periodic constant block Jacobi supra-Laplacian `ℒ` on `Fin T × V`. -/
@[expose] noncomputable def constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    Matrix (Fin T × V) (Fin T × V) ℝ :=
  periodicBlockJacobi T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω)

theorem constBlockJacobiSupraLap_def (T : ℕ) [NeZero T] (ω : ℝ) :
    constBlockJacobiSupraLap G T ω =
      periodicBlockJacobi T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) := rfl

end ConstantBlockJacobi

end Papers.arxiv_2301_13159
