module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "Full Waveform Inversion and
   Lagrange Multipliers", arXiv:2311.11010 (arXiv:2311.11010v1), https://arxiv.org/abs/2311.11010v1,
   DOI: https://doi.org/10.1093/gji/ggae148. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2311_11010.WaveOperator

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Standard Lagrangian Saddle-Point System, Adjoint-State Iteration, and Reduced FWI Gradient

This module formalizes Section 3.1 ("The Standard Lagrangian") and Appendix A ("FWI method") of
Ali Gholami, *Full Waveform Inversion and Lagrange Multipliers* (`arXiv:2311.11010v1`),
under standard Lean axioms:

1. **Standard $2 \times 2$ block saddle-point system and min-max optimality (`fwiSaddleMatrix`,
   `IsStandardSaddleSol`, `isUnit_fwiSaddleMatrix_iff`, `fwiSaddleMatrix_mulVec_eq_iff`,
   `gradient_fwiLagrangian_eq_zero_iff_isStandardSaddleSol`,
   `isSaddlePointOn_fwiLagrangian_iff`)**:
   block matrix formulation of the coupled forward and adjoint equations, determinant and
   invertibility equivalence with $A(m)$, equivalence with vanishing partial Fréchet gradients of
   $\mathcal{L}(m, u, v)$ in $(v, u)$, and exact global saddle-point characterization via
   `IsSaddlePointOn Set.univ Set.univ`.
2. **Closed-form forward/adjoint-state FWI iteration (`adjointStateWavefield`,
   `adjointStateMultiplier`, `adjointStateModelNext`, `isStandardSaddleSol_iff_eq_adjointState`,
   `existsUnique_isSaddlePointOn_fwiLagrangian`, `isFwiKKTPoint_adjointState_iff`)**:
   unique primal–dual saddle-point solution $u^+(m) = A(m)^{-1} b^*$,
   $v^+(m) = A(m)^{-\top} P^\top (d^* - P u^+(m))$, automatic satisfaction of the state and
   adjoint KKT conditions, reduction of full KKT stationarity to the zero-lag cross-correlation
   condition $\langle v^+(m), D_{tt} u^+(m) \rangle_t = 0$, and exact-data fixed-point properties.
3. **Reduced-space FWI objective and adjoint-state gradient theorem (`reducedFwiObjective`,
   `fwiLagrangian_adjointStateWavefield_eq`, `hasFDerivAt_adjointStateWavefield`,
   `hasGradientAt_reducedFwiObjective`, `gradient_reducedFwiObjective`,
   `adjoint_spaceMulBilin_flip_adjointState`, `adjointStateModelNext_eq_sub_gradient_div`)**:
   exact Fréchet derivative of $m \mapsto A(m)^{-1} b^*$, adjoint-state Fréchet gradient identity
   $\nabla \mathcal{R}(m) = (\frac{\partial A(m)}{\partial m} u)^\top A(m)^{-\top} P^\top
   (d^* - P u) = \langle v^+(m), D_{tt} u^+(m) \rangle_t$, and identification of the standard FWI
   model update with diagonally preconditioned gradient descent on $\mathcal{R}(m)$.

## Main declarations

* `Papers.arxiv_2311_11010.fwiSaddleMatrix`,
  `Papers.arxiv_2311_11010.isUnit_fwiSaddleMatrix_iff`
* `Papers.arxiv_2311_11010.IsStandardSaddleSol`,
  `Papers.arxiv_2311_11010.fwiSaddleMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2311_11010.gradient_fwiLagrangian_eq_zero_iff_isStandardSaddleSol`,
  `Papers.arxiv_2311_11010.isSaddlePointOn_fwiLagrangian_iff`
* `Papers.arxiv_2311_11010.adjointStateWavefield`,
  `Papers.arxiv_2311_11010.adjointStateMultiplier`,
  `Papers.arxiv_2311_11010.adjointStateModelNext`,
  `Papers.arxiv_2311_11010.isStandardSaddleSol_iff_eq_adjointState`,
  `Papers.arxiv_2311_11010.existsUnique_isSaddlePointOn_fwiLagrangian`,
  `Papers.arxiv_2311_11010.isFwiKKTPoint_adjointState_iff`
* `Papers.arxiv_2311_11010.reducedFwiObjective`,
  `Papers.arxiv_2311_11010.fwiLagrangian_adjointStateWavefield_eq`,
  `Papers.arxiv_2311_11010.hasFDerivAt_adjointStateWavefield`,
  `Papers.arxiv_2311_11010.hasGradientAt_reducedFwiObjective`,
  `Papers.arxiv_2311_11010.gradient_reducedFwiObjective`,
  `Papers.arxiv_2311_11010.adjoint_spaceMulBilin_flip_adjointState`,
  `Papers.arxiv_2311_11010.adjointStateModelNext_eq_sub_gradient_div`

## Source correspondence

Read against `2023_multiplier.tex` (`arXiv:2311.11010v1`):
* `\label{fwi_min_max}`: `isSaddlePointOn_fwiLagrangian_iff`,
  `isSaddlePointOn_fwiLagrangian_adjointState`, `existsUnique_isSaddlePointOn_fwiLagrangian`.
* `\label{redused}`: `fwiSaddleMatrix`, `isUnit_fwiSaddleMatrix_iff`, `IsStandardSaddleSol`,
  `fwiSaddleMatrix_mulVec_eq_iff`, `gradient_fwiLagrangian_eq_zero_iff_isStandardSaddleSol`.
* `\label{redused2}`, `\label{redused2c}`:
  `adjointStateWavefield`, `adjointStateMultiplier`, `adjointStateModelNext`,
  `isStandardSaddleSol_iff_eq_adjointState`, `isFwiKKTPoint_adjointState_iff`,
  `adjointStateWavefield_eq_of_isFwiSolution`, `adjointStateMultiplier_eq_zero_of_isFwiSolution`,
  `adjointStateModelNext_eq_self_of_isFwiSolution`.
* `\label{FWI_obj}`: `reducedFwiObjective`, `reducedFwiObjective_nonneg`,
  `fwiLagrangian_adjointStateWavefield_eq`.
* `\label{FWI_grad}`: `hasFDerivAt_waveMatrix_toEuclideanLin`,
  `hasFDerivAt_adjointStateWavefield`, `adjoint_spaceMulBilin_flip_apply`,
  `adjoint_spaceMulBilin_flip_adjointState`, `hasGradientAt_reducedFwiObjective`,
  `gradient_reducedFwiObjective`, `adjointStateModelNext_eq_sub_gradient_div`,
  `inner_gradient_adjointStateModelNext_sub_neg`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2311_11010

/-! ### 1. Standard $2 \times 2$ Block Saddle-Point System and Min-Max Optimality -/

section SaddleMatrix

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Lower-triangular $2 \times 2$ block saddle-point matrix
$\begin{pmatrix} A(m) & 0 \\ P^\top P & A(m)^\top \end{pmatrix}$ on
$(X \times T) \oplus (X \times T)$ associated with the standard FWI Lagrangian. -/
noncomputable def fwiSaddleMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (m : EuclideanSpace ℝ X) : Matrix ((X × T) ⊕ (X × T)) ((X × T) ⊕ (X × T)) ℝ :=
  Matrix.fromBlocks (waveMatrix Dtt L0 m) 0 (Pᵀ * P) (waveMatrix Dtt L0 m)ᵀ

/-- Definitional unfolding of `fwiSaddleMatrix`. -/
theorem fwiSaddleMatrix_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (m : EuclideanSpace ℝ X) :
    fwiSaddleMatrix Dtt L0 P m =
      Matrix.fromBlocks (waveMatrix Dtt L0 m) 0 (Pᵀ * P) (waveMatrix Dtt L0 m)ᵀ := by rfl

/-- Top-left `(inl, inl)` block entry of `fwiSaddleMatrix`. -/
@[simp, grind =] theorem fwiSaddleMatrix_apply_inl_inl (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    fwiSaddleMatrix Dtt L0 P m (Sum.inl i) (Sum.inl j) = waveMatrix Dtt L0 m i j := by rfl

/-- Top-right `(inl, inr)` block entry of `fwiSaddleMatrix`. -/
@[simp, grind =] theorem fwiSaddleMatrix_apply_inl_inr (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    fwiSaddleMatrix Dtt L0 P m (Sum.inl i) (Sum.inr j) = 0 := by rfl

/-- Bottom-left `(inr, inl)` block entry of `fwiSaddleMatrix`. -/
@[simp, grind =] theorem fwiSaddleMatrix_apply_inr_inl (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    fwiSaddleMatrix Dtt L0 P m (Sum.inr i) (Sum.inl j) = (Pᵀ * P) i j := by rfl

/-- Bottom-right `(inr, inr)` block entry of `fwiSaddleMatrix`. -/
@[simp, grind =] theorem fwiSaddleMatrix_apply_inr_inr (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (m : EuclideanSpace ℝ X) (i j : X × T) :
    fwiSaddleMatrix Dtt L0 P m (Sum.inr i) (Sum.inr j) = (waveMatrix Dtt L0 m)ᵀ i j := by rfl

/-- Determinant of `fwiSaddleMatrix`: $\det S(m) = (\det A(m))^2$. -/
theorem det_fwiSaddleMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (m : EuclideanSpace ℝ X) :
    (fwiSaddleMatrix Dtt L0 P m).det = (waveMatrix Dtt L0 m).det ^ 2 := by
  rw [fwiSaddleMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, sq]

/-- The $2 \times 2$ block saddle-point matrix `fwiSaddleMatrix Dtt L0 P m` is invertible if and
only if the discretized wave matrix `waveMatrix Dtt L0 m` is invertible. -/
theorem isUnit_fwiSaddleMatrix_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (m : EuclideanSpace ℝ X) :
    IsUnit (fwiSaddleMatrix Dtt L0 P m) ↔ IsUnit (waveMatrix Dtt L0 m) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_fwiSaddleMatrix, sq,
    IsUnit.mul_iff, and_self]

end SaddleMatrix

section SaddleSystem

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- Coupled forward and adjoint optimality equations for a wavefield–multiplier pair
`(uPlus, vPlus)` of the standard FWI Lagrangian at fixed model `m`:
$A(m) u^+ = b^*$ and $P^\top (P u^+ - d^*) + A(m)^\top v^+ = 0$. -/
def IsStandardSaddleSol (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (uPlus vPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
    Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
      (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0

/-- Definitional unfolding of `IsStandardSaddleSol`. -/
theorem isStandardSaddleSol_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus =
      ((waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0) := by rfl

/-- Equivalence characterization of `IsStandardSaddleSol`. -/
@[simp, grind =] theorem isStandardSaddleSol_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} {uPlus vPlus : EuclideanSpace ℝ (X × T)} :
    IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0 := by rfl

/-- Equivalence between the $2 \times 2$ block linear system
`fwiSaddleMatrix Dtt L0 P m *ᵥ Sum.elim uPlus.ofLp vPlus.ofLp =
  Sum.elim bStar.ofLp (Pᵀ.toEuclideanLin dStar).ofLp`
and `IsStandardSaddleSol`. -/
theorem fwiSaddleMatrix_mulVec_eq_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X)
    (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    fwiSaddleMatrix Dtt L0 P m *ᵥ Sum.elim uPlus.ofLp vPlus.ofLp =
        Sum.elim bStar.ofLp (Pᵀ.toEuclideanLin dStar).ofLp ↔
      IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus := by
  rw [fwiSaddleMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero, Sum.elim_eq_iff, isStandardSaddleSol_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using h),
      fun h ↦ by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h⟩
  · have hPP : (Pᵀ * P) *ᵥ uPlus.ofLp = (Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus)).ofLp := by
      rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, Matrix.toLpLin_apply]
    rw [hPP]
    constructor
    · intro h
      apply WithLp.ofLp_injective 2
      have h' : (Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus)).ofLp +
          ((waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus).ofLp =
          (Pᵀ.toEuclideanLin dStar).ofLp := by
        simpa [Matrix.toLpLin_apply] using h
      rw [map_sub, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_zero, sub_add_eq_add_sub, h',
        sub_self]
    · intro h
      have h' := congrArg WithLp.ofLp h
      rw [map_sub, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_zero, sub_add_eq_add_sub,
        sub_eq_zero] at h'
      simpa [Matrix.toLpLin_apply] using h'

/-- Vanishing of the partial Fréchet gradients of `fwiLagrangian` with respect to the multiplier
`v` and wavefield `u` at `(uPlus, vPlus)` is equivalent to `IsStandardSaddleSol`. -/
theorem gradient_fwiLagrangian_eq_zero_iff_isStandardSaddleSol (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    gradient (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' vPlus) uPlus = 0 ↔
      IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus := by
  simp [sub_eq_zero]

private lemma inner_toEuclideanLin_transpose_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma fwiLagrangian_wavefield_add (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v h : EuclideanSpace ℝ (X × T)) :
    fwiLagrangian Dtt L0 P bStar dStar m (u + h) v =
      fwiLagrangian Dtt L0 P bStar dStar m u v +
        ⟪Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v, h⟫_ℝ +
        (1 / 2 : ℝ) * ‖P.toEuclideanLin h‖ ^ 2 := by
  have hsub : P.toEuclideanLin (u + h) - dStar =
      (P.toEuclideanLin u - dStar) + P.toEuclideanLin h := by
    rw [map_add, sub_add_eq_add_sub, add_sub_right_comm]
  have hnorm : ‖P.toEuclideanLin (u + h) - dStar‖ ^ 2 =
      ‖P.toEuclideanLin u - dStar‖ ^ 2 +
        2 * ⟪Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar), h⟫_ℝ +
        ‖P.toEuclideanLin h‖ ^ 2 := by
    rw [hsub, norm_add_sq_real, inner_toEuclideanLin_transpose_left]
  have hinner : ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin (u + h) - bStar⟫_ℝ =
      ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ +
        ⟪(waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v, h⟫_ℝ := by
    rw [map_add, add_sub_right_comm, inner_add_right, inner_toEuclideanLin_transpose_left]
  rw [fwiLagrangian_def, fwiLagrangian_def, hnorm, hinner, inner_add_left]
  ring

/-- **Global min-max saddle-point characterization of the standard FWI Lagrangian**:
`(uPlus, vPlus)` is a global saddle point (`IsSaddlePointOn Set.univ Set.univ`) of
`(u, v) ↦ fwiLagrangian Dtt L0 P bStar dStar m u v` if and only if `(uPlus, vPlus)` satisfies
`IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus`. -/
theorem isSaddlePointOn_fwiLagrangian_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ fwiLagrangian Dtt L0 P bStar dStar m u v) uPlus vPlus ↔
      IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus := by
  rw [isStandardSaddleSol_iff]
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · let r := (waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar
      have hv := hs uPlus (Set.mem_univ _) (vPlus + r) (Set.mem_univ _)
      dsimp only at hv
      rw [fwiLagrangian_def, fwiLagrangian_def, inner_add_left] at hv
      have hr0 : ⟪r, r⟫_ℝ ≤ 0 := by linarith
      rw [real_inner_self_nonpos] at hr0
      exact sub_eq_zero.mp hr0
    · let g := Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus
      by_contra hg_ne
      have ha_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
      let b := ‖P.toEuclideanLin g‖ ^ 2
      have hb_nonneg : 0 ≤ b := sq_nonneg _
      have hb1_pos : 0 < b + 1 := by linarith
      let t : ℝ := -‖g‖ ^ 2 / (b + 1)
      have hu := hs (uPlus + t • g) (Set.mem_univ _) vPlus (Set.mem_univ _)
      dsimp only at hu
      rw [fwiLagrangian_wavefield_add, inner_smul_right, real_inner_self_eq_norm_sq,
        map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hu
      have hquad : 0 ≤ t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * (t ^ 2 * b) := by
        dsimp [g, b] at hu ⊢
        linarith
      have hident : t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * (t ^ 2 * b) =
          -((‖g‖ ^ 2) ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) := by
        dsimp [t]
        field_simp [hb1_pos.ne']
        ring
      have hneg : t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * (t ^ 2 * b) < 0 := by
        rw [hident, neg_div]
        exact neg_lt_zero.mpr (div_pos (by positivity) (by positivity))
      linarith
  · rintro ⟨hu, hv⟩ u' _ v' _
    dsimp only
    rw [fwiLagrangian_of_waveEq P dStar hu v']
    have hsplit : u' = uPlus + (u' - uPlus) := (add_sub_cancel uPlus u').symm
    rw [hsplit, fwiLagrangian_wavefield_add, fwiLagrangian_of_waveEq P dStar hu vPlus, hv,
      inner_zero_left, add_zero]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖P.toEuclideanLin (u' - uPlus)‖ ^ 2 := by positivity
    linarith

end SaddleSystem

/-! ### 2. Closed-Form Forward/Adjoint Iteration and Saddle-Point Uniqueness -/

section ForwardWavefield

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Closed-form forward wavefield $u^+(m) = A(m)^{-1} b^*$ in standard reduced-space FWI. -/
noncomputable def adjointStateWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin bStar

/-- Definitional unfolding of `adjointStateWavefield`. -/
theorem adjointStateWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (m : EuclideanSpace ℝ X) :
    adjointStateWavefield Dtt L0 bStar m = (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin bStar := by rfl

/-- When `waveMatrix Dtt L0 m` is invertible, `adjointStateWavefield Dtt L0 bStar m` satisfies
the forward wave equation $A(m) u^+(m) = b^*$. -/
theorem waveMatrix_toEuclideanLin_adjointStateWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) {m : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    (waveMatrix Dtt L0 m).toEuclideanLin (adjointStateWavefield Dtt L0 bStar m) = bStar := by
  have hdet : IsUnit (waveMatrix Dtt L0 m).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [adjointStateWavefield_def, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- At an exact FWI solution `(m, uStar)` with invertible `waveMatrix Dtt L0 m`,
`adjointStateWavefield` recovers `uStar`. -/
theorem adjointStateWavefield_eq_of_isFwiSolution {D : Type*}
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} {P : Matrix D (X × T) ℝ}
    {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar m uStar)
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    adjointStateWavefield Dtt L0 bStar m = uStar := by
  have hdet : IsUnit (waveMatrix Dtt L0 m).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [isFwiSolution_iff] at hsol
  rw [adjointStateWavefield_def, ← hsol.1, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]

end ForwardWavefield

section AdjointStateIteration

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- Closed-form adjoint Lagrange multiplier $v^+(m) = A(m)^{-\top} P^\top (d^* - P u^+(m))$
propagating the data residual backward through $A(m)^{-\top}$. -/
noncomputable def adjointStateMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹ᵀ.toEuclideanLin
    (Pᵀ.toEuclideanLin (dStar - P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))

/-- Definitional unfolding of `adjointStateMultiplier`. -/
theorem adjointStateMultiplier_def (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    adjointStateMultiplier Dtt L0 P bStar dStar m =
      (waveMatrix Dtt L0 m)⁻¹ᵀ.toEuclideanLin
        (Pᵀ.toEuclideanLin (dStar - P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))) :=
  by rfl

/-- One step of the standard reduced-space FWI model update
$m^+ = m - \alpha \frac{\langle v^+(m), D_{tt} u^+(m) \rangle_t}
{\langle D_{tt} u^+(m), D_{tt} u^+(m) \rangle_t}$. -/
noncomputable def adjointStateModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt α m (adjointStateWavefield Dtt L0 bStar m)
    (adjointStateMultiplier Dtt L0 P bStar dStar m)

/-- Definitional unfolding of `adjointStateModelNext`. -/
theorem adjointStateModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) (m : EuclideanSpace ℝ X) :
    adjointStateModelNext Dtt L0 P bStar dStar α m =
      fwiModelUpdate Dtt α m (adjointStateWavefield Dtt L0 bStar m)
        (adjointStateMultiplier Dtt L0 P bStar dStar m) := by rfl

/-- Spatial coordinate formula for `adjointStateModelNext`. -/
@[simp, grind =] theorem adjointStateModelNext_apply (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) (m : EuclideanSpace ℝ X) (x : X) :
    adjointStateModelNext Dtt L0 P bStar dStar α m x =
      m x - α * (timeInner (adjointStateMultiplier Dtt L0 P bStar dStar m)
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x /
          timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
            (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x) := by
  rw [adjointStateModelNext_def, fwiModelUpdate_apply]

/-- When `waveMatrix Dtt L0 m` is invertible, `adjointStateMultiplier Dtt L0 P bStar dStar m`
satisfies the adjoint wave equation $A(m)^\top v^+(m) = P^\top (d^* - P u^+(m))$. -/
theorem waveMatrix_transpose_toEuclideanLin_adjointStateMultiplier
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {m : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin (adjointStateMultiplier Dtt L0 P bStar dStar m) =
      Pᵀ.toEuclideanLin (dStar - P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) := by
  have hdetT : IsUnit (waveMatrix Dtt L0 m)ᵀ.det := by
    simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [adjointStateMultiplier_def, Matrix.transpose_nonsing_inv, Matrix.toEuclideanLin,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdetT,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- When `waveMatrix Dtt L0 m` is invertible, `(adjointStateWavefield, adjointStateMultiplier)`
solves the standard saddle-point system `IsStandardSaddleSol`. -/
theorem isStandardSaddleSol_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsStandardSaddleSol Dtt L0 P bStar dStar m
      (adjointStateWavefield Dtt L0 bStar m)
      (adjointStateMultiplier Dtt L0 P bStar dStar m) := by
  rw [isStandardSaddleSol_iff]
  refine ⟨waveMatrix_toEuclideanLin_adjointStateWavefield Dtt L0 bStar hA, ?_⟩
  rw [waveMatrix_transpose_toEuclideanLin_adjointStateMultiplier Dtt L0 P bStar dStar hA,
    ← map_add, sub_add_sub_cancel, sub_self, map_zero]

/-- **Unique solvability of the standard saddle-point system**: when `waveMatrix Dtt L0 m` is
invertible, `(uPlus, vPlus)` solves `IsStandardSaddleSol` if and only if
`uPlus = adjointStateWavefield Dtt L0 bStar m` and
`vPlus = adjointStateMultiplier Dtt L0 P bStar dStar m`. -/
theorem isStandardSaddleSol_iff_eq_adjointState {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    {uPlus vPlus : EuclideanSpace ℝ (X × T)} :
    IsStandardSaddleSol Dtt L0 P bStar dStar m uPlus vPlus ↔
      uPlus = adjointStateWavefield Dtt L0 bStar m ∧
        vPlus = adjointStateMultiplier Dtt L0 P bStar dStar m := by
  constructor
  · rw [isStandardSaddleSol_iff]
    rintro ⟨hu, hv⟩
    have hdet : IsUnit (waveMatrix Dtt L0 m).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
    have hdetT : IsUnit (waveMatrix Dtt L0 m)ᵀ.det := by
      simpa only [Matrix.det_transpose] using hdet
    have hu_eq : uPlus = adjointStateWavefield Dtt L0 bStar m := by
      rw [adjointStateWavefield_def, ← hu, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hATv : (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus =
        Pᵀ.toEuclideanLin (dStar - P.toEuclideanLin uPlus) := by
      rw [eq_neg_of_add_eq_zero_right hv, ← map_neg, neg_sub]
    have hv_eq : vPlus = adjointStateMultiplier Dtt L0 P bStar dStar m := by
      calc vPlus
          = ((waveMatrix Dtt L0 m)ᵀ)⁻¹.toEuclideanLin
              ((waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus) := by
              rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
                Matrix.nonsing_inv_mul _ hdetT, Matrix.toLpLin_one, LinearMap.id_apply]
        _ = adjointStateMultiplier Dtt L0 P bStar dStar m := by
              rw [hATv, hu_eq, ← Matrix.transpose_nonsing_inv, adjointStateMultiplier_def]
    exact ⟨hu_eq, hv_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact isStandardSaddleSol_adjointState Dtt L0 P bStar dStar hA

/-- When `waveMatrix Dtt L0 m` is invertible, `(adjointStateWavefield, adjointStateMultiplier)` is
a global saddle point of `fwiLagrangian` on `Set.univ × Set.univ`. -/
theorem isSaddlePointOn_fwiLagrangian_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsSaddlePointOn Set.univ Set.univ
      (fun u v ↦ fwiLagrangian Dtt L0 P bStar dStar m u v)
      (adjointStateWavefield Dtt L0 bStar m)
      (adjointStateMultiplier Dtt L0 P bStar dStar m) :=
  (isSaddlePointOn_fwiLagrangian_iff Dtt L0 P bStar dStar m _ _).mpr
    (isStandardSaddleSol_adjointState Dtt L0 P bStar dStar hA)

/-- Characterization of global saddle points of `fwiLagrangian` under
`IsUnit (waveMatrix Dtt L0 m)`. -/
theorem isSaddlePointOn_fwiLagrangian_iff_eq_adjointState {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    {u v : EuclideanSpace ℝ (X × T)} :
    IsSaddlePointOn Set.univ Set.univ
        (fun u' v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' v') u v ↔
      u = adjointStateWavefield Dtt L0 bStar m ∧
        v = adjointStateMultiplier Dtt L0 P bStar dStar m := by
  rw [isSaddlePointOn_fwiLagrangian_iff, isStandardSaddleSol_iff_eq_adjointState hA]

omit [DecidableEq D] in
/-- **Existence and uniqueness of the global min-max saddle point**: when `waveMatrix Dtt L0 m` is
invertible, `(adjointStateWavefield Dtt L0 bStar m,
adjointStateMultiplier Dtt L0 P bStar dStar m)` is the unique pair `(u, v)` satisfying
`IsSaddlePointOn Set.univ Set.univ` for `fwiLagrangian`. -/
theorem existsUnique_isSaddlePointOn_fwiLagrangian (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    ∃! uv : EuclideanSpace ℝ (X × T) × EuclideanSpace ℝ (X × T),
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ fwiLagrangian Dtt L0 P bStar dStar m u v) uv.1 uv.2 := by
  classical
  refine ⟨(adjointStateWavefield Dtt L0 bStar m, adjointStateMultiplier Dtt L0 P bStar dStar m),
    isSaddlePointOn_fwiLagrangian_adjointState Dtt L0 P bStar dStar hA, ?_⟩
  rintro ⟨u, v⟩ huv
  rw [isSaddlePointOn_fwiLagrangian_iff_eq_adjointState hA] at huv
  exact Prod.ext huv.1 huv.2

omit [DecidableEq D] in
/-- Automatic satisfaction of the state KKT condition $\nabla_v \mathcal{L} = 0$ at
`adjointStateWavefield`. -/
theorem gradient_fwiLagrangian_multiplier_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    (v : EuclideanSpace ℝ (X × T)) :
    gradient (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m
      (adjointStateWavefield Dtt L0 bStar m) v') v = 0 := by
  rw [gradient_fwiLagrangian_multiplier,
    waveMatrix_toEuclideanLin_adjointStateWavefield Dtt L0 bStar hA, sub_self]

/-- Automatic satisfaction of the adjoint KKT condition $\nabla_u \mathcal{L} = 0$ at
`(adjointStateWavefield, adjointStateMultiplier)`. -/
theorem gradient_fwiLagrangian_wavefield_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    gradient (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u'
      (adjointStateMultiplier Dtt L0 P bStar dStar m))
      (adjointStateWavefield Dtt L0 bStar m) = 0 :=
  ((gradient_fwiLagrangian_eq_zero_iff_isStandardSaddleSol Dtt L0 P bStar dStar m _ _).mpr
    (isStandardSaddleSol_adjointState Dtt L0 P bStar dStar hA)).2

/-- Since the forward and adjoint KKT equations hold automatically for
`(adjointStateWavefield, adjointStateMultiplier)` when `IsUnit (waveMatrix Dtt L0 m)`, full KKT
stationarity `IsFwiKKTPoint` reduces to the zero-lag cross-correlation condition
$\langle v^+(m), D_{tt} u^+(m) \rangle_t = 0$. -/
theorem isFwiKKTPoint_adjointState_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsFwiKKTPoint Dtt L0 P bStar dStar m
        (adjointStateWavefield Dtt L0 bStar m)
        (adjointStateMultiplier Dtt L0 P bStar dStar m) ↔
      timeInner (adjointStateMultiplier Dtt L0 P bStar dStar m)
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) = 0 := by
  have hs := isStandardSaddleSol_iff.mp
    (isStandardSaddleSol_adjointState Dtt L0 P bStar dStar hA)
  rw [isFwiKKTPoint_iff_eqs, hs.1, hs.2]
  simp

/-- At an exact FWI solution `(m, uStar)` with invertible `waveMatrix Dtt L0 m`, the adjoint
Lagrange multiplier vanishes (`adjointStateMultiplier = 0`). -/
theorem adjointStateMultiplier_eq_zero_of_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar m uStar)
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    adjointStateMultiplier Dtt L0 P bStar dStar m = 0 := by
  rw [adjointStateMultiplier_def, adjointStateWavefield_eq_of_isFwiSolution hsol hA,
    (isFwiSolution_iff.mp hsol).2, sub_self, map_zero, map_zero]

/-- Fixed-point property of standard FWI: every exact FWI solution `m` with invertible
`waveMatrix Dtt L0 m` is a fixed point of `adjointStateModelNext` for every step size `α`. -/
theorem adjointStateModelNext_eq_self_of_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    (α : ℝ) {m : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar m uStar)
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    adjointStateModelNext Dtt L0 P bStar dStar α m = m := by
  rw [adjointStateModelNext_def, adjointStateMultiplier_eq_zero_of_isFwiSolution hsol hA,
    fwiModelUpdate_zero_multiplier]

end AdjointStateIteration

/-! ### 3. Reduced-Space FWI Objective and Adjoint-State Gradient Theorem -/

section ReducedFwiObjective

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Reduced-space FWI objective functional
$\mathcal{R}(m) = \frac{1}{2} \|P A(m)^{-1} b^* - d^*\|_2^2$. -/
noncomputable def reducedFwiObjective (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) : ℝ :=
  (1 / 2 : ℝ) * ‖P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m) - dStar‖ ^ 2

/-- Definitional unfolding of `reducedFwiObjective`. -/
theorem reducedFwiObjective_def (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    reducedFwiObjective Dtt L0 P bStar dStar m =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m) - dStar‖ ^ 2 :=
  by rfl

/-- The reduced-space FWI objective is everywhere nonnegative. -/
theorem reducedFwiObjective_nonneg (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) : 0 ≤ reducedFwiObjective Dtt L0 P bStar dStar m := by
  rw [reducedFwiObjective_def]
  positivity

/-- Relation between `reducedFwiObjective` and `fwiDataMisfit`. -/
theorem reducedFwiObjective_eq_half_fwiDataMisfit (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    reducedFwiObjective Dtt L0 P bStar dStar m =
      (1 / 2 : ℝ) * fwiDataMisfit P dStar (adjointStateWavefield Dtt L0 bStar m) := by
  rw [reducedFwiObjective_def, fwiDataMisfit_def]

/-- At an exact FWI solution `(m, uStar)` with invertible `waveMatrix Dtt L0 m`,
`reducedFwiObjective` vanishes. -/
theorem reducedFwiObjective_eq_zero_of_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar m uStar)
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    reducedFwiObjective Dtt L0 P bStar dStar m = 0 := by
  rw [reducedFwiObjective_def, adjointStateWavefield_eq_of_isFwiSolution hsol hA,
    (isFwiSolution_iff.mp hsol).2, sub_self, norm_zero, sq, mul_zero, mul_zero]

/-- Variable-projection reduction: when `waveMatrix Dtt L0 m` is invertible, substituting
`u = adjointStateWavefield Dtt L0 bStar m` into `fwiLagrangian` eliminates the multiplier `v` and
yields `reducedFwiObjective Dtt L0 P bStar dStar m` for every `v`. -/
theorem fwiLagrangian_adjointStateWavefield_eq (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    (v : EuclideanSpace ℝ (X × T)) :
    fwiLagrangian Dtt L0 P bStar dStar m (adjointStateWavefield Dtt L0 bStar m) v =
      reducedFwiObjective Dtt L0 P bStar dStar m := by
  rw [fwiLagrangian_of_waveEq P dStar
    (waveMatrix_toEuclideanLin_adjointStateWavefield Dtt L0 bStar hA) v, reducedFwiObjective_def]

end ReducedFwiObjective

section WavefieldDerivative

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Exact Fréchet derivative of the forward operator action $m' \mapsto A(m') u$ at fixed
wavefield `u`: $\frac{\partial (A(m) u)}{\partial m} \delta m = \delta m \circ (D_{tt} u)$. -/
theorem hasFDerivAt_waveMatrix_toEuclideanLin (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (u : EuclideanSpace ℝ (X × T)) (m : EuclideanSpace ℝ X) :
    HasFDerivAt (fun m' ↦ (waveMatrix Dtt L0 m').toEuclideanLin u)
      (spaceMulBilin.flip (Dtt.toEuclideanLin u)).toContinuousLinearMap m := by
  let L := (spaceMulBilin.flip (Dtt.toEuclideanLin u)).toContinuousLinearMap
  have heq : (fun m' ↦ (waveMatrix Dtt L0 m').toEuclideanLin u) =
      fun m' ↦ L0.toEuclideanLin u + L m' := by
    ext m' xt
    simp [L, waveMatrix_toEuclideanLin_apply, add_comm]
  rw [heq]
  simpa only [zero_add] using (hasFDerivAt_const (L0.toEuclideanLin u) m).fun_add L.hasFDerivAt

private lemma continuous_waveMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ) :
    Continuous (waveMatrix Dtt L0) := by
  refine continuous_pi fun xt ↦ continuous_pi fun yz ↦ ?_
  have hfun : (fun m' : EuclideanSpace ℝ X ↦ waveMatrix Dtt L0 m' xt yz) =
      fun m' ↦ EuclideanSpace.proj xt.1 m' * Dtt xt yz + L0 xt yz := by
    ext m'
    simp [waveMatrix_apply, EuclideanSpace.proj, PiLp.proj_apply]
  rw [hfun]
  exact ((EuclideanSpace.proj xt.1).continuous.mul continuous_const).add continuous_const

private lemma isInvertible_and_inverse_waveMatrix_clm {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    (waveMatrix Dtt L0 m).toEuclideanLin.toContinuousLinearMap.IsInvertible ∧
      (waveMatrix Dtt L0 m).toEuclideanLin.toContinuousLinearMap.inverse =
        (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin.toContinuousLinearMap := by
  have hdet : IsUnit (waveMatrix Dtt L0 m).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  let Aclm := (waveMatrix Dtt L0 m).toEuclideanLin.toContinuousLinearMap
  let Ainv := (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hTS : Aclm.comp Ainv = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (X × T)) := by
    ext v
    simp only [Aclm, Ainv, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.id_apply]
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have hST : Ainv.comp Aclm = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (X × T)) := by
    ext v
    simp only [Aclm, Ainv, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.id_apply]
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hTS hST,
    ContinuousLinearMap.inverse_eq hTS hST⟩

/-- **Fréchet derivative of the forward wavefield `adjointStateWavefield`**: when
`waveMatrix Dtt L0 m` is invertible, differentiating $u^+(m) = A(m)^{-1} b^*$ gives
$D u^+(m)[\delta m] = -A(m)^{-1} (\delta m \circ D_{tt} u^+(m))$. -/
theorem hasFDerivAt_adjointStateWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) {m : EuclideanSpace ℝ X}
    (hA : IsUnit (waveMatrix Dtt L0 m)) :
    HasFDerivAt (adjointStateWavefield Dtt L0 bStar)
      (-((waveMatrix Dtt L0 m)⁻¹.toEuclideanLin.toContinuousLinearMap.comp
        (spaceMulBilin.flip
          (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))).toContinuousLinearMap))
      m := by
  let Aclm : EuclideanSpace ℝ X → (EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T)) :=
    fun m' ↦ (waveMatrix Dtt L0 m').toEuclideanLin.toContinuousLinearMap
  let Ainv : EuclideanSpace ℝ X → (EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T)) :=
    fun m' ↦ (waveMatrix Dtt L0 m')⁻¹.toEuclideanLin.toContinuousLinearMap
  let dT_lin : EuclideanSpace ℝ X →ₗ[ℝ]
      (EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T)) :=
    { toFun := fun δm ↦ ((spaceMulBilin δm).comp Dtt.toEuclideanLin).toContinuousLinearMap
      map_add' := fun δm₁ δm₂ ↦ by ext u; simp
      map_smul' := fun c δm ↦ by ext u; simp }
  let dT := dT_lin.toContinuousLinearMap
  have hT_eq : Aclm = fun m' ↦ (Aclm m - dT m) + dT m' := by
    ext m' u xt
    have hsub := congrArg (fun w : EuclideanSpace ℝ (X × T) ↦ w xt)
      (waveMatrix_toEuclideanLin_sub Dtt L0 m' m u)
    simp only [Aclm, dT, dT_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.comp_apply, spaceMulBilin_apply, add_apply, sub_apply,
      PiLp.add_apply, PiLp.sub_apply] at hsub ⊢
    rw [spaceMul_sub_left, PiLp.sub_apply] at hsub
    linarith
  have hT_fderiv : HasFDerivAt Aclm dT m := by
    rw [hT_eq]
    simpa only [zero_add] using (hasFDerivAt_const (Aclm m - dT m) m).fun_add dT.hasFDerivAt
  obtain ⟨hTm_inv, hTm_inv_eq⟩ := isInvertible_and_inverse_waveMatrix_clm hA
  have hdet_ne : (waveMatrix Dtt L0 m).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero
  have hev_unit : ∀ᶠ m' in 𝓝 m, IsUnit (waveMatrix Dtt L0 m') := by
    have hcont := (continuous_waveMatrix Dtt L0).matrix_det.continuousAt (x := m)
    filter_upwards [hcont.eventually_ne hdet_ne] with m' hm'
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm')
  have hev_S : Ainv =ᶠ[𝓝 m] fun m' ↦ (Aclm m').inverse := by
    filter_upwards [hev_unit] with m' hm'
    exact (isInvertible_and_inverse_waveMatrix_clm hm').2.symm
  have hS_fderiv := (hT_fderiv.clm_inverse_of_completeSpace hTm_inv).congr_of_eventuallyEq hev_S
  have happly :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (X × T)) bStar).hasFDerivAt.comp m hS_fderiv
  have hfun : (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (X × T)) bStar ∘ Ainv) =
      adjointStateWavefield Dtt L0 bStar := by
    ext m' xt; rfl
  rw [hfun] at happly
  refine happly.congr_fderiv ?_
  ext δm xt
  simp only [Aclm, dT, dT_lin, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.flip_apply, hTm_inv_eq]
  rfl

/-- Adjoint of `spaceMulBilin.flip w` equals the partial time inner product
`fun v ↦ timeInner v w`. -/
@[simp] theorem adjoint_spaceMulBilin_flip_apply (w v : EuclideanSpace ℝ (X × T)) :
    LinearMap.adjoint (spaceMulBilin.flip w) v = timeInner v w := by
  refine ext_inner_right ℝ fun δm ↦ ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.flip_apply, spaceMulBilin_apply,
    inner_spaceMul_right]

end WavefieldDerivative

section ReducedFwiGradient

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- **Jacobian-transpose adjoint-state identity**:
$\left(\frac{\partial A(m)}{\partial m} u^+(m)\right)^\top
A(m)^{-\top} P^\top (d^* - P u^+(m)) = \langle v^+(m), D_{tt} u^+(m) \rangle_t$. -/
theorem adjoint_spaceMulBilin_flip_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    LinearMap.adjoint
        (spaceMulBilin.flip (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))
        ((waveMatrix Dtt L0 m)⁻¹ᵀ.toEuclideanLin
          (Pᵀ.toEuclideanLin (dStar - P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))) =
      timeInner (adjointStateMultiplier Dtt L0 P bStar dStar m)
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) := by
  rw [adjoint_spaceMulBilin_flip_apply, adjointStateMultiplier_def]

/-- **Adjoint-State Gradient Theorem**: when `waveMatrix Dtt L0 m` is invertible, the exact
Fréchet gradient of the reduced FWI objective `reducedFwiObjective Dtt L0 P bStar dStar` at `m` is
the zero-lag temporal cross-correlation
$\nabla \mathcal{R}(m) = \langle v^+(m), D_{tt} u^+(m) \rangle_t$. -/
theorem hasGradientAt_reducedFwiObjective (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    HasGradientAt (reducedFwiObjective Dtt L0 P bStar dStar)
      (timeInner (adjointStateMultiplier Dtt L0 P bStar dStar m)
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))
      m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let u := adjointStateWavefield Dtt L0 bStar m
  have hmisfit : HasFDerivAt (fun u' ↦ (1 / 2 : ℝ) * ‖P.toEuclideanLin u' - dStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T))
        (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar))) u := by
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_fwiLagrangian_wavefield Dtt L0 P bStar dStar m u 0)
    have hfun : (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' 0) =
        fun u' ↦ (1 / 2 : ℝ) * ‖P.toEuclideanLin u' - dStar‖ ^ 2 := by
      ext u'; exact fwiLagrangian_zero_multiplier Dtt L0 P bStar dStar m u'
    rw [hfun, map_zero, add_zero] at hg
    exact hg
  have hcomp := hmisfit.comp m (hasFDerivAt_adjointStateWavefield Dtt L0 bStar hA)
  have hred : ((fun u' ↦ (1 / 2 : ℝ) * ‖P.toEuclideanLin u' - dStar‖ ^ 2) ∘
      adjointStateWavefield Dtt L0 bStar) = reducedFwiObjective Dtt L0 P bStar dStar := by
    ext m'; rfl
  rw [hred] at hcomp
  refine hcomp.congr_fderiv ?_
  ext δm
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    InnerProductSpace.toDual_apply_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.flip_apply, spaceMulBilin_apply]
  rw [inner_neg_right, ← inner_neg_left, ← map_neg, neg_sub,
    inner_toEuclideanLin_transpose_left, ← adjointStateMultiplier_def, inner_spaceMul_right]

/-- Exact `gradient` formula for `reducedFwiObjective` under `IsUnit (waveMatrix Dtt L0 m)`. -/
@[simp] theorem gradient_reducedFwiObjective (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    gradient (reducedFwiObjective Dtt L0 P bStar dStar) m =
      timeInner (adjointStateMultiplier Dtt L0 P bStar dStar m)
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) :=
  (hasGradientAt_reducedFwiObjective Dtt L0 P bStar dStar hA).gradient

/-- Expressing `gradient (reducedFwiObjective Dtt L0 P bStar dStar) m` directly in the
Jacobian-transpose form $(\frac{\partial A(m)}{\partial m} u^+(m))^\top A(m)^{-\top} P^\top
(d^* - P u^+(m))$. -/
theorem gradient_reducedFwiObjective_eq_adjoint (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    gradient (reducedFwiObjective Dtt L0 P bStar dStar) m =
      LinearMap.adjoint
        (spaceMulBilin.flip (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))
        ((waveMatrix Dtt L0 m)⁻¹ᵀ.toEuclideanLin
          (Pᵀ.toEuclideanLin
            (dStar - P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))) := by
  rw [gradient_reducedFwiObjective Dtt L0 P bStar dStar hA,
    adjoint_spaceMulBilin_flip_adjointState]

/-- **Standard FWI is diagonally preconditioned gradient descent on `reducedFwiObjective`**:
when `waveMatrix Dtt L0 m` is invertible, `adjointStateModelNext` subtracts `α` times the
reduced-objective gradient divided coordinatewise by the temporal illumination energy
$\langle D_{tt} u^+(m), D_{tt} u^+(m) \rangle_t$. -/
theorem adjointStateModelNext_eq_sub_gradient_div (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    adjointStateModelNext Dtt L0 P bStar dStar α m =
      WithLp.toLp 2 fun x ↦
        m x - α * (gradient (reducedFwiObjective Dtt L0 P bStar dStar) m x /
          timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
            (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x) := by
  ext x
  rw [adjointStateModelNext_apply, gradient_reducedFwiObjective Dtt L0 P bStar dStar hA]

/-- Pointwise coordinate form of `adjointStateModelNext_eq_sub_gradient_div`. -/
theorem adjointStateModelNext_apply_eq_sub_gradient_div (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) (x : X) :
    adjointStateModelNext Dtt L0 P bStar dStar α m x =
      m x - α * (gradient (reducedFwiObjective Dtt L0 P bStar dStar) m x /
        timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
          (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x) := by
  rw [adjointStateModelNext_apply, gradient_reducedFwiObjective Dtt L0 P bStar dStar hA]

/-- For every `0 ≤ α` and nonsingular `waveMatrix Dtt L0 m`, the step
`adjointStateModelNext Dtt L0 P bStar dStar α m - m` has nonpositive inner product with
`gradient (reducedFwiObjective Dtt L0 P bStar dStar) m`. -/
theorem inner_gradient_adjointStateModelNext_sub_nonpos (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {α : ℝ} (hα : 0 ≤ α) {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    ⟪gradient (reducedFwiObjective Dtt L0 P bStar dStar) m,
      adjointStateModelNext Dtt L0 P bStar dStar α m - m⟫_ℝ ≤ 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    adjointStateModelNext_apply_eq_sub_gradient_div Dtt L0 P bStar dStar α hA,
    sub_sub_cancel_left]
  refine Finset.sum_nonpos fun x _ ↦ ?_
  let g := gradient (reducedFwiObjective Dtt L0 P bStar dStar) m x
  let d := timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
    (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x
  have hd : 0 ≤ d := timeInner_self_nonneg _ x
  have hterm : -(α * (g / d)) * g = -(α * (g ^ 2 / d)) := by ring
  change -(α * (g / d)) * g ≤ 0
  rw [hterm]
  exact neg_nonpos.mpr (mul_nonneg hα (div_nonneg (sq_nonneg _) hd))

/-- Under strictly positive step size `0 < α`, strictly positive temporal illumination energy at
every spatial point, and nonvanishing reduced gradient $\nabla \mathcal{R}(m) \ne 0$, the update
step `adjointStateModelNext Dtt L0 P bStar dStar α m - m` is a strict descent direction for
`reducedFwiObjective`. -/
theorem inner_gradient_adjointStateModelNext_sub_neg (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {α : ℝ} (hα : 0 < α) {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
      (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x)
    (hgrad : gradient (reducedFwiObjective Dtt L0 P bStar dStar) m ≠ 0) :
    ⟪gradient (reducedFwiObjective Dtt L0 P bStar dStar) m,
      adjointStateModelNext Dtt L0 P bStar dStar α m - m⟫_ℝ < 0 := by
  have hex : ∃ x0 : X, gradient (reducedFwiObjective Dtt L0 P bStar dStar) m x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hgrad (by ext x; exact hall x)
  obtain ⟨x0, hx0⟩ := hex
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    adjointStateModelNext_apply_eq_sub_gradient_div Dtt L0 P bStar dStar α hA,
    sub_sub_cancel_left]
  let g := gradient (reducedFwiObjective Dtt L0 P bStar dStar) m
  let d := timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
    (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
  have hle : ∀ x ∈ (Finset.univ : Finset X), -(α * (g x / d x)) * g x ≤ (0 : ℝ) := fun x _ ↦ by
    have hterm : -(α * (g x / d x)) * g x = -(α * (g x ^ 2 / d x)) := by ring
    rw [hterm]
    exact neg_nonpos.mpr (mul_nonneg hα.le (div_nonneg (sq_nonneg _) (hpos x).le))
  have hlt : -(α * (g x0 / d x0)) * g x0 < (0 : ℝ) := by
    have hterm : -(α * (g x0 / d x0)) * g x0 = -(α * (g x0 ^ 2 / d x0)) := by ring
    rw [hterm]
    exact neg_lt_zero.mpr (mul_pos hα (div_pos (sq_pos_of_ne_zero hx0) (hpos x0)))
  exact lt_of_lt_of_eq (Finset.sum_lt_sum hle ⟨x0, Finset.mem_univ x0, hlt⟩) Finset.sum_const_zero

end ReducedFwiGradient

/-! ### 4. Concrete Causal 1D Instantiation -/

section CausalInstantiation

/-- On any causal 1D acoustic wave grid `Fin N_x × Fin N_t` with `0 < dx`, `0 < dt`, and
nonnegative squared slowness `∀ x, 0 ≤ m x`, the standard FWI Lagrangian admits a unique global
saddle point `(adjointStateWavefield, adjointStateMultiplier)` and exact adjoint-state
gradient. -/
theorem existsUnique_isSaddlePointOn_causalWaveMatrix {D : Type*} [Fintype D] [DecidableEq D]
    (N_x N_t : ℕ) {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    {m : EuclideanSpace ℝ (Fin N_x)} (hm : ∀ x : Fin N_x, 0 ≤ m x)
    (P : Matrix D (Fin N_x × Fin N_t) ℝ)
    (bStar : EuclideanSpace ℝ (Fin N_x × Fin N_t)) (dStar : EuclideanSpace ℝ D) :
    let Dtt := acousticTimeDeriv (Fin N_x) (causalSecondDiff N_t dt)
    let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D N_x dx) (Fin N_t)
    (∃! uv : EuclideanSpace ℝ (Fin N_x × Fin N_t) × EuclideanSpace ℝ (Fin N_x × Fin N_t),
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ fwiLagrangian Dtt L0 P bStar dStar m u v) uv.1 uv.2) ∧
      HasGradientAt (reducedFwiObjective Dtt L0 P bStar dStar)
        (timeInner (adjointStateMultiplier Dtt L0 P bStar dStar m)
          (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)))
        m := by
  intro Dtt L0
  have hA : IsUnit (waveMatrix Dtt L0 m) := by
    have hc := isUnit_causalWaveMatrix N_x N_t hdx hdt hm
    rwa [causalWaveMatrix_def, acousticWaveMatrix_def] at hc
  exact ⟨existsUnique_isSaddlePointOn_fwiLagrangian Dtt L0 P bStar dStar hA,
    hasGradientAt_reducedFwiObjective Dtt L0 P bStar dStar hA⟩

end CausalInstantiation

end Papers.arxiv_2311_11010
