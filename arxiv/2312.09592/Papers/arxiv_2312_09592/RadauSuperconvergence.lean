module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Right Gauss–Radau Temporal DG Matrices and Collocation Superconvergence

This module formalizes the temporal discontinuous Galerkin (DG) nodal discretization on right
Legendre–Gauss–Radau points and the Banach-space collocation superconvergence theory underlying
the spectral discontinuous Galerkin (SDG) method, proved under standard Lean axioms.

## Main declarations
All declarations below are in `namespace Papers.«arxiv-2312.09592»`:
* Right Gauss–Radau nodes, weights, and Lagrange basis: `radauRefNode`, `radauRefWeight`,
  `radauUnitNode`, `radauNode`, `radauLagrange`, `interpolatoryUnitRule_radauUnitNode_weights`,
  `isExactOfDegree_radauUnitNode`.
* Temporal DG matrices $L$, $L_\Delta$, and $\tilde{L} = L_\Delta L^{-1}$: `sdgMatrixL`,
  `sdgMatrixLDelta`, `sdgMatrixLWave`, `isUnit_sdgMatrixLDelta`, `isUnit_sdgMatrixL`,
  `sdgMatrixL_inv_apply`, `neg_sdgMatrixL_inv_mul_radauRefWeight`,
  `sdgMatrixL_inv_mulVec_eval_neg_one`, `sdgMatrixLWave_mulVec_eval_neg_one`,
  `sdgMatrixLWave_zero_mul_radauRefWeight`, `sdgMatrixLWave_succ_mul_radauRefWeight`.
* Guillou–Soulé / Alekseev–Gröbner Banach-space collocation superconvergence and nodal
  specializations: `norm_collocation_stageOut_superconvergence_le`, `radauCollocationTableau`,
  `radauCollocationTableau_stageOutNonauto_eq_last`,
  `radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave`,
  `norm_radauCollocation_stageOut_superconvergence_le`,
  `norm_radauCollocation_last_superconvergence_le`, `lobattoCollocationTableau`,
  `norm_lobattoCollocation_stageOut_superconvergence_le`, `uniformCollocationTableau`,
  `norm_uniformCollocation_stageOut_superconvergence_le`.
## Source correspondence
* `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 4.1):
  - Equations `(eq:uh)`–`(eq:weak-delta)` and matrices $L$, $L_\Delta$, $\tilde{L}$ (lines 319–354,
    400–438): `radauNode`, `radauLagrange`, `sdgMatrixL`, `sdgMatrixLDelta`, `sdgMatrixLWave`,
    `radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave`.
  - Superconvergence of right Gauss–Radau ($2p + 1$, local $O(\Delta t^{2p+2})$, lines 444–450) and
    Remark 4.2 order reduction for Gauss–Lobatto ($2p$) and uniform ($p + 1$, lines 451–453):
    `norm_collocation_stageOut_superconvergence_le`,
    `norm_radauCollocation_last_superconvergence_le`,
    `norm_lobattoCollocation_stageOut_superconvergence_le`,
    `norm_uniformCollocation_stageOut_superconvergence_le`.
-/
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Polynomial Matrix Topology ContDiff
namespace Papers.arxiv_2312_09592
private lemma poly_eval_contDiff (p : ℝ[X]) (n : ℕ∞ω) : ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n
private lemma coe_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top
/-! ### 1. Right Gauss–Radau Nodes, Weights, and Lagrange Basis -/
/-- The `p + 1` right Legendre–Gauss–Radau nodes on the reference interval `(-1, 1]`. -/
def radauRefNode (p : ℕ) : Fin (p + 1) → ℝ := Quadrature.flgrNode (p + 1)
theorem radauRefNode_def (p : ℕ) : radauRefNode p = Quadrature.flgrNode (p + 1) := rfl
@[grind =] theorem radauRefNode_apply (p : ℕ) (m : Fin (p + 1)) : radauRefNode p m =
    Quadrature.flgrNode (p + 1) m := rfl
/-- The `p + 1` right Legendre–Gauss–Radau quadrature weights on `[-1, 1]`. -/
def radauRefWeight (p : ℕ) : Fin (p + 1) → ℝ := Quadrature.flgrWeight (p + 1)
theorem radauRefWeight_def (p : ℕ) : radauRefWeight p = Quadrature.flgrWeight (p + 1) := rfl
@[grind =] theorem radauRefWeight_apply (p : ℕ) (m : Fin (p + 1)) : radauRefWeight p m =
    Quadrature.flgrWeight (p + 1) m := rfl
theorem radauRefNode_mem_Ioc (p : ℕ) (m : Fin (p + 1)) : radauRefNode p m ∈ Set.Ioc (-1 : ℝ) 1 :=
    Quadrature.flgrNode_mem_Ioc (p + 1) m
theorem radauRefNode_mem_Icc (p : ℕ) (m : Fin (p + 1)) : radauRefNode p m ∈ Set.Icc (-1 : ℝ) 1 :=
    Set.Ioc_subset_Icc_self (radauRefNode_mem_Ioc p m)
@[simp] theorem radauRefNode_last (p : ℕ) : radauRefNode p (Fin.last p) = 1 :=
    Quadrature.flgrNode_last p
theorem strictMono_radauRefNode (p : ℕ) : StrictMono (radauRefNode p) :=
    Quadrature.strictMono_flgrNode (p + 1)
theorem injective_radauRefNode (p : ℕ) : Function.Injective (radauRefNode p) :=
    Quadrature.injective_flgrNode (p + 1)
theorem radauRefWeight_pos (p : ℕ) (m : Fin (p + 1)) : 0 < radauRefWeight p m :=
    Quadrature.flgrWeight_pos (p + 1) m
theorem radauRefWeight_ne_zero (p : ℕ) (m : Fin (p + 1)) : radauRefWeight p m ≠ 0 :=
    (radauRefWeight_pos p m).ne'
theorem sum_radauRefWeight (p : ℕ) : ∑ m : Fin (p + 1), radauRefWeight p m = 2 :=
    Quadrature.sum_flgrWeight p
/-- Degree-`2p` polynomial exactness of reference right Gauss–Radau quadrature on `[-1, 1]`. -/
theorem integral_poly_eq_sum_radauRefWeight (p : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ 2 * p) : ∫ x in
    (-1 : ℝ)..1, q.eval x = ∑ m : Fin (p + 1), radauRefWeight p m * q.eval (radauRefNode p m) :=
    Quadrature.integral_poly_eq_sum_flgrWeight p hq
/-- The `p + 1` right Legendre–Gauss–Radau nodes mapped affinely to `(0, 1]`. -/
def radauUnitNode (p : ℕ) (m : Fin (p + 1)) : ℝ := (radauRefNode p m + 1) / 2
theorem radauUnitNode_def (p : ℕ) : radauUnitNode p = fun m ↦ (radauRefNode p m + 1) / 2 := rfl
@[simp, grind =] theorem radauUnitNode_apply (p : ℕ) (m : Fin (p + 1)) : radauUnitNode p m =
    (radauRefNode p m + 1) / 2 := rfl
theorem radauRefNode_eq_affine_radauUnitNode (p : ℕ) (m : Fin (p + 1)) : radauRefNode p m = -1 + 2
    * radauUnitNode p m := (by rw [radauUnitNode_apply]; ring)
theorem radauUnitNode_mem_Ioc (p : ℕ) (m : Fin (p + 1)) : radauUnitNode p m ∈ Set.Ioc (0 : ℝ) 1 :=
    by
  have hm := radauRefNode_mem_Ioc p m
  rw [radauUnitNode_apply]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
theorem radauUnitNode_mem_Icc (p : ℕ) (m : Fin (p + 1)) : radauUnitNode p m ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioc_subset_Icc_self (radauUnitNode_mem_Ioc p m)
theorem radauUnitNode_last (p : ℕ) : radauUnitNode p (Fin.last p) = 1 := by
  rw [radauUnitNode_apply, radauRefNode_last]; norm_num
theorem strictMono_radauUnitNode (p : ℕ) : StrictMono (radauUnitNode p) := fun _ _ hij ↦ by
  have h := strictMono_radauRefNode p hij; simp only [radauUnitNode_apply]; linarith
theorem injective_radauUnitNode (p : ℕ) : Function.Injective (radauUnitNode p) :=
    (strictMono_radauUnitNode p).injective
/-- The `j`-th cardinal Lagrange polynomial on the reference right Gauss–Radau grid `(-1, 1]`. -/
def radauLagrange (p : ℕ) (j : Fin (p + 1)) : ℝ[X] := Lagrange.basis Finset.univ (radauRefNode p) j
theorem radauLagrange_def (p : ℕ) (j : Fin (p + 1)) : radauLagrange p j = Lagrange.basis
    Finset.univ (radauRefNode p) j := rfl
/-- Affine invariance between unit and reference right Gauss–Radau Lagrange basis polynomials. -/
theorem eval_basis_radauUnitNode (p : ℕ) (j : Fin (p + 1)) (τ : ℝ) : (Lagrange.basis Finset.univ
    (radauUnitNode p) j).eval τ = (radauLagrange p j).eval (-1 + 2 * τ) := by
  rw [radauLagrange_def, funext (radauRefNode_eq_affine_radauUnitNode p),
    Lagrange.eval_basis_affine (by norm_num : (2 : ℝ) ≠ 0) j τ]
private lemma integral_basis_radauUnitNode (p : ℕ) (j : Fin (p + 1)) (c : ℝ) : ∫ τ in (0 : ℝ)..c,
    (Lagrange.basis Finset.univ (radauUnitNode p) j).eval τ = (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..(-1 +
    2 * c), (radauLagrange p j).eval s := by
  have hfun : (fun τ : ℝ ↦ (Lagrange.basis Finset.univ (radauUnitNode p) j).eval τ) = fun τ : ℝ ↦
    (radauLagrange p j).eval (2 * τ + (-1)) :=
    funext fun τ ↦ by rw [eval_basis_radauUnitNode, add_comm (-1 : ℝ) (2 * τ)]
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := c)
    (f := fun s : ℝ ↦ (radauLagrange p j).eval s) (by norm_num : (2 : ℝ) ≠ 0) (-1)
  simp only [mul_zero, zero_add, smul_eq_mul] at hcomp
  rw [hfun, hcomp, add_comm (2 * c) (-1)]; ring
/-- The weights of the interpolatory unit quadrature rule on `radauUnitNode p` equal half the
reference right Gauss–Radau weights `radauRefWeight p m / 2`. -/
theorem interpolatoryUnitRule_radauUnitNode_weights (p : ℕ) (m : Fin (p + 1)) :
    (Quadrature.interpolatoryUnitRule (radauUnitNode p)).weights m = radauRefWeight p m / 2 := by
  rw [Quadrature.interpolatoryUnitRule_weights, integral_basis_radauUnitNode,
    show (-1 : ℝ) + 2 * 1 = 1 by norm_num, radauRefWeight_apply, Quadrature.flgrWeight_def,
    radauLagrange_def, radauRefNode_def]; ring
/-- **Unit right Gauss–Radau quadrature exactness**: the interpolatory unit rule on `radauUnitNode
p` integrates every polynomial of degree at most `2 * p` exactly over `[0, 1]`. -/
theorem isExactOfDegree_radauUnitNode (p : ℕ) : (Quadrature.interpolatoryUnitRule (radauUnitNode
    p)).IsExactOfDegree (2 * p) := by
  intro q hq; let aff : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  let qRef : ℝ[X] := q.comp aff
  have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hqRef_deg : qRef.natDegree ≤ 2 * p := (Polynomial.natDegree_comp_le.trans
    (Nat.mul_le_mul_left _ haff_deg)).trans (by simpa using hq)
  have hqRef_eval : ∀ s : ℝ, qRef.eval s = q.eval ((s + 1) / 2) := fun s ↦ by
    simp only [qRef, aff, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; congr 1; ring
  have hint : ∫ τ in (0 : ℝ)..1, q.eval τ = (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, qRef.eval s := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := fun τ : ℝ ↦ q.eval τ) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
    rw [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, smul_eq_mul] at hcomp
    have hrew : (∫ s in (-1 : ℝ)..1, qRef.eval s) = ∫ s in (-1 : ℝ)..1, q.eval ((1 / 2 : ℝ) * s + 1
      / 2) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hqRef_eval]; congr 1; ring
    rw [hrew, hcomp]; ring
  rw [hint, integral_poly_eq_sum_radauRefWeight p hqRef_deg, Finset.mul_sum,
    Quadrature.UnitRule.eval_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Quadrature.interpolatoryUnitRule_nodes, interpolatoryUnitRule_radauUnitNode_weights,
    hqRef_eval, ← radauUnitNode_apply, smul_eq_mul]; ring
theorem isPositive_radauUnitNode (p : ℕ) : (Quadrature.interpolatoryUnitRule (radauUnitNode
    p)).IsPositive := fun m ↦ by
  rw [interpolatoryUnitRule_radauUnitNode_weights]; exact half_pos (radauRefWeight_pos p m)
/-- Physical right Gauss–Radau nodes `t_{n, m} = t_n + dt * radauUnitNode p m`. -/
def radauNode (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) : ℝ := t_n + dt * radauUnitNode p m
theorem radauNode_def (t_n dt : ℝ) (p : ℕ) : radauNode t_n dt p = fun m ↦ t_n + dt * radauUnitNode
    p m := rfl
@[simp, grind =] theorem radauNode_apply (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) : radauNode t_n dt
    p m = t_n + dt * radauUnitNode p m := rfl
theorem radauNode_eq_add_half_mul (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) : radauNode t_n dt p m =
    t_n + (dt / 2) * (radauRefNode p m + 1) := by
  rw [radauNode_apply, radauUnitNode_apply]; ring
theorem radauNode_mem_Ioc {t_n dt : ℝ} (hdt : 0 < dt) (p : ℕ) (m : Fin (p + 1)) : radauNode t_n dt
    p m ∈ Set.Ioc t_n (t_n + dt) := by
  have hm := radauUnitNode_mem_Ioc p m
  rw [radauNode_apply]; exact ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
theorem lt_radauNode_zero {t_n dt : ℝ} (hdt : 0 < dt) (p : ℕ) : t_n < radauNode t_n dt p 0 :=
    (radauNode_mem_Ioc hdt p 0).1
theorem strictMono_radauNode {t_n dt : ℝ} (hdt : 0 < dt) (p : ℕ) : StrictMono (radauNode t_n dt p)
    := fun _ _ hij ↦ by
  simp only [radauNode_apply]; nlinarith [strictMono_radauUnitNode p hij]
theorem injective_radauNode {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ) : Function.Injective (radauNode t_n
    dt p) := fun _ _ hij ↦ injective_radauUnitNode p (mul_left_cancel₀ hdt (add_left_cancel hij))
theorem radauNode_last (t_n dt : ℝ) (p : ℕ) : radauNode t_n dt p (Fin.last p) = t_n + dt :=
    by
  rw [radauNode_apply, radauUnitNode_last, mul_one]
/-! ### 2. Temporal DG Matrices $L$, $L_\Delta$, and $\tilde{L} = L_\Delta L^{-1}$ -/
theorem eval_radauLagrange_node (p : ℕ) (i j : Fin (p + 1)) : (radauLagrange p i).eval
    (radauRefNode p j) = if j = i then 1 else 0 := by
  rw [radauLagrange_def]; split_ifs with hji
  · subst hji; exact Lagrange.eval_basis_self (injective_radauRefNode p).injOn (Finset.mem_univ _)
  · exact Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ _)
theorem eval_radauLagrange_one (p : ℕ) (i : Fin (p + 1)) : (radauLagrange p i).eval 1 = if i =
    Fin.last p then 1 else 0 := by
  conv_lhs => rw [← radauRefNode_last p]
  rw [eval_radauLagrange_node]; by_cases hi : i = Fin.last p
  · subst hi; simp
  · simp [hi, Ne.symm hi]
theorem natDegree_radauLagrange_le (p : ℕ) (i : Fin (p + 1)) : (radauLagrange p i).natDegree ≤ p :=
    by
  rw [radauLagrange_def]
  have hd := Lagrange.natDegree_basis (injective_radauRefNode p).injOn (Finset.mem_univ i)
  simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le
theorem sum_eval_radauLagrange (p : ℕ) (x : ℝ) : ∑ j : Fin (p + 1), (radauLagrange p j).eval x = 1
    := by
  simp only [radauLagrange_def, ← Polynomial.eval_finsetSum]
  rw [Lagrange.sum_basis (injective_radauRefNode p).injOn Finset.univ_nonempty, Polynomial.eval_one]
/-- Mass-lumping orthogonality of `radauLagrange` on `[-1, 1]`. -/
theorem integral_radauLagrange_mul (p : ℕ) (i j : Fin (p + 1)) : ∫ t in (-1 : ℝ)..1, (radauLagrange
    p i).eval t * (radauLagrange p j).eval t = if i = j then radauRefWeight p j else 0 := by
  let q : ℝ[X] := radauLagrange p i * radauLagrange p j
  have hq_deg : q.natDegree ≤ 2 * p := Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_radauLagrange_le p i) (natDegree_radauLagrange_le p j)).trans_eq (two_mul p).symm)
  have hfun : (fun t : ℝ ↦ (radauLagrange p i).eval t * (radauLagrange p j).eval t) = fun t : ℝ ↦
    q.eval t := funext fun _ ↦ Polynomial.eval_mul.symm
  rw [hfun, integral_poly_eq_sum_radauRefWeight p hq_deg, Finset.sum_eq_single j]
  · by_cases hij : i = j
    · subst hij; simp [q, Polynomial.eval_mul, eval_radauLagrange_node]
    · simp [q, Polynomial.eval_mul, eval_radauLagrange_node, hij, Ne.symm hij]
  · intro m _ hmj; simp [q, Polynomial.eval_mul, eval_radauLagrange_node, hmj]
  · intro hj; exact absurd (Finset.mem_univ j) hj
/-- The reference temporal DG stiffness-flux matrix $L \in \mathbb{R}^{(p+1)\times(p+1)}$ with
entries $L_{i, j} = \int_{-1}^1 \ell_i'(t)\ell_j(t)\,dt - \delta_{i, p}\delta_{j, p}$. -/
def sdgMatrixL (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun i j ↦ (∫ t in (-1 :
    ℝ)..1, (radauLagrange p i).derivative.eval t * (radauLagrange p j).eval t) - if i = Fin.last p
    ∧ j = Fin.last p then 1 else 0
theorem sdgMatrixL_def (p : ℕ) : sdgMatrixL p = Matrix.of fun i j ↦ (∫ t in (-1 : ℝ)..1,
    (radauLagrange p i).derivative.eval t * (radauLagrange p j).eval t) - if i = Fin.last p ∧ j =
    Fin.last p then 1 else 0 := rfl
@[simp, grind =] theorem sdgMatrixL_apply (p : ℕ) (i j : Fin (p + 1)) : sdgMatrixL p i j = (∫ t in
    (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t * (radauLagrange p j).eval t) - if i =
    Fin.last p ∧ j = Fin.last p then 1 else 0 := rfl
/-- The bidiagonal backward-difference preconditioner $L_\Delta \in \mathbb{R}^{(p+1)\times(p+1)}$
with `-1` on the main diagonal, `+1` on the first subdiagonal `i.1 = j.1 + 1`, and `0` elsewhere.
-/
def sdgMatrixLDelta (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun i j ↦ if i = j
    then -1 else if i.1 = j.1 + 1 then 1 else 0
theorem sdgMatrixLDelta_def (p : ℕ) : sdgMatrixLDelta p = Matrix.of fun i j ↦ if i = j then -1 else
    if i.1 = j.1 + 1 then 1 else 0 := rfl
@[simp, grind =] theorem sdgMatrixLDelta_apply (p : ℕ) (i j : Fin (p + 1)) : sdgMatrixLDelta p i j
    = if i = j then -1 else if i.1 = j.1 + 1 then 1 else 0 := rfl
theorem isLowerTriangular_sdgMatrixLDelta (p : ℕ) : (sdgMatrixLDelta p).IsLowerTriangular := by
  intro i j hij; have hlt : i < j := hij
  have hsub : i.1 ≠ j.1 + 1 := (by have : i.1 < j.1 := hlt; omega)
  simp [sdgMatrixLDelta_apply, hlt.ne, hsub]
@[simp] theorem det_sdgMatrixLDelta (p : ℕ) : (sdgMatrixLDelta p).det = (-1 : ℝ) ^ (p + 1) := by
  rw [Matrix.det_of_isLowerTriangular (sdgMatrixLDelta p) (isLowerTriangular_sdgMatrixLDelta p)]
  simp [sdgMatrixLDelta_apply]
theorem isUnit_sdgMatrixLDelta (p : ℕ) : IsUnit (sdgMatrixLDelta p) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_sdgMatrixLDelta]
  exact IsUnit.pow (p + 1) (isUnit_iff_ne_zero.mpr (by norm_num))
private lemma sdgMatrixL_mulVec_eval_poly_raw (p : ℕ) {u : ℝ[X]} (hu : u.natDegree ≤ p) (i : Fin (p
    + 1)) : (sdgMatrixL p *ᵥ fun j ↦ u.eval (radauRefNode p j)) i = (∫ t in (-1 : ℝ)..1,
    (radauLagrange p i).derivative.eval t * u.eval t) - if i = Fin.last p then u.eval 1 else 0 :=
    by
  have hrecon : ∀ t : ℝ, ∑ j : Fin (p + 1), (radauLagrange p j).eval t * u.eval (radauRefNode p j)
    = u.eval t :=
    fun t ↦ by simpa [radauLagrange_def, Lagrange.nodalReconstruct_apply, smul_eq_mul] using
      Lagrange.nodalReconstruct_eval_poly (injective_radauRefNode p) hu t
  rw [Matrix.mulVec, dotProduct]; simp only [sdgMatrixL_apply, sub_mul]
  rw [Finset.sum_sub_distrib]; congr 1
  · simp_rw [← intervalIntegral.integral_mul_const, mul_assoc]
    have hsum := intervalIntegral.integral_finsetSum (a := (-1 : ℝ)) (b := 1) (μ := volume) (s :=
      Finset.univ) (f := fun j t ↦ (radauLagrange p i).derivative.eval t * ((radauLagrange p
      j).eval t * u.eval (radauRefNode p j))) fun j _ ↦ ((radauLagrange p
      i).derivative.continuous.mul ((radauLagrange p j).continuous.mul
      continuous_const)).intervalIntegrable _ _
    rw [← hsum]; exact intervalIntegral.integral_congr fun t _ ↦ by rw [← Finset.mul_sum, hrecon]
  · rw [Finset.sum_eq_single (Fin.last p)]
    · by_cases hi : i = Fin.last p <;> simp [hi, radauRefNode_last]
    · intro j _ hj; simp [hj]
    · intro hl; exact absurd (Finset.mem_univ _) hl
/-- Integration-by-parts action of `sdgMatrixL p` on nodal evaluations of any polynomial `u` of
degree at most `p`. -/
theorem sdgMatrixL_mulVec_eval_poly (p : ℕ) {u : ℝ[X]} (hu : u.natDegree ≤ p) (i : Fin (p + 1)) :
    (sdgMatrixL p *ᵥ fun j ↦ u.eval (radauRefNode p j)) i = -(radauLagrange p i).eval (-1) * u.eval
    (-1) - ∫ t in (-1 : ℝ)..1, (radauLagrange p i).eval t * u.derivative.eval t := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1) (u := fun
    t ↦ u.eval t) (u' := fun t ↦ u.derivative.eval t) (v := fun t ↦ (radauLagrange p i).eval t) (v'
    := fun t ↦ (radauLagrange p i).derivative.eval t) (fun t _ ↦ u.hasDerivAt t) (fun t _ ↦
    (radauLagrange p i).hasDerivAt t) (u.derivative.continuous.intervalIntegrable _ _)
    ((radauLagrange p i).derivative.continuous.intervalIntegrable _ _)
  have hc1 : (∫ t in (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t * u.eval t) =
      ∫ t in (-1 : ℝ)..1, u.eval t * (radauLagrange p i).derivative.eval t := by simp_rw [mul_comm]
  have hc2 : (∫ t in (-1 : ℝ)..1, u.derivative.eval t * (radauLagrange p i).eval t) =
      ∫ t in (-1 : ℝ)..1, (radauLagrange p i).eval t * u.derivative.eval t := by simp_rw [mul_comm]
  rw [sdgMatrixL_mulVec_eval_poly_raw p hu i, hc1, hibp, hc2, eval_radauLagrange_one]
  split_ifs <;> ring
private def sdgMatrixLInvAux (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun m j ↦
    -(1 / radauRefWeight p j) * ∫ s in (-1 : ℝ)..radauRefNode p m, (radauLagrange p j).eval s
private theorem sdgMatrixL_mul_invAux (p : ℕ) : sdgMatrixL p * sdgMatrixLInvAux p = 1 := by
  ext i j; let g : ℝ[X] := radauLagrange p j
  let G : ℝ[X] := ∑ k : Fin (p + 1), Polynomial.C (radauRefWeight p j * ((Polynomial.jacobiPoly ℝ 0
    0 k).eval (radauRefNode p j) / Polynomial.jacobiNormSq 0 0 k)) * Quadrature.integratedLegendre
    k
  have hG_deriv : G.derivative = g := by
    simp only [G, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
      Quadrature.derivative_integratedLegendre]
    exact (Quadrature.lagrangeBasis_flgrNode_eq_sum_jacobiPoly (p + 1) j).symm
  have hG_neg_one : G.eval (-1) = 0 := by
    rw [Polynomial.eval_finsetSum]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Polynomial.eval_mul, Quadrature.eval_neg_one_integratedLegendre, mul_zero]
  have hG_eval : ∀ τ : ℝ, G.eval τ = ∫ s in (-1 : ℝ)..τ, g.eval s := fun τ ↦ by
    have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) τ, HasDerivAt (fun x : ℝ ↦ G.eval x) (g.eval s) s :=
      fun s _ ↦ by simpa [hG_deriv] using G.hasDerivAt s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (g.continuous.intervalIntegrable (-1)
      τ), hG_neg_one, sub_zero]
  have hG_deg : G.natDegree ≤ p + 1 := (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le
    (p + 1)).mpr ⟨Nat.zero_le _, fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
    ((Quadrature.natDegree_integratedLegendre k).le.trans (Nat.succ_le_succ (Fin.is_le k)))⟩)
  let u : ℝ[X] := Lagrange.interpolate Finset.univ (radauRefNode p) (fun m ↦ G.eval (radauRefNode p
    m))
  have hinj : Set.InjOn (radauRefNode p) (Finset.univ : Finset (Fin (p + 1))) :=
    (injective_radauRefNode p).injOn
  have hu_deg_lt : u.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt (fun m ↦ G.eval (radauRefNode p m)) hinj
    rwa [Finset.card_univ, Fintype.card_fin] at hlt
  have hu_deg : u.natDegree ≤ p := by
    rcases eq_or_ne u 0 with hu0 | hu0
    · simp [hu0]
    · rw [Polynomial.degree_eq_natDegree hu0] at hu_deg_lt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hu_deg_lt)
  have hu_node : ∀ m : Fin (p + 1), u.eval (radauRefNode p m) = G.eval (radauRefNode p m) := fun m
    ↦ Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ m)
  let R : ℝ[X] := Polynomial.jacobiPoly ℝ 0 0 (p + 1) - Polynomial.jacobiPoly ℝ 0 0 p
  have hR_fac : R = (Polynomial.X - 1) * Polynomial.jacobiPoly ℝ 1 0 p :=
    Quadrature.jacobiPoly_zero_zero_sub_prev p
  have hPne : Polynomial.jacobiPoly ℝ 1 0 p ≠ 0 := Polynomial.jacobiPoly_ne_zero_of_gt_neg_one
    (by norm_num) 0 p
  have hX1ne : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := (Polynomial.C_1 (R := ℝ)) ▸
    Polynomial.X_sub_C_ne_zero (1 : ℝ)
  have hRne : R ≠ 0 := hR_fac ▸ mul_ne_zero hX1ne hPne
  have hRdeg_nat : R.natDegree = p + 1 := by
    rw [hR_fac, Polynomial.natDegree_mul hX1ne hPne, show (Polynomial.X - 1 : ℝ[X]).natDegree = 1
      from (Polynomial.C_1 (R := ℝ)) ▸ Polynomial.natDegree_X_sub_C (1 : ℝ),
      Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) p, add_comm]
  have hRdeg : R.degree = ((p + 1 : ℕ) : WithBot ℕ) := (Polynomial.degree_eq_natDegree hRne).trans
    (by exact_mod_cast hRdeg_nat)
  let D : ℝ[X] := G - u
  have hD_deg : D.natDegree ≤ p + 1 := (Polynomial.natDegree_sub_le G u).trans (max_le hG_deg
    (hu_deg.trans (Nat.le_succ p)))
  let q : ℝ[X] := D / R; let r : ℝ[X] := D % R
  have hdiv : R * q + r = D := EuclideanDomain.div_add_mod D R
  have hr_deg : r.degree < #(Finset.univ : Finset (Fin (p + 1))) := by
    simpa [hRdeg] using Polynomial.degree_mod_lt D hRne
  have hr_zero_nodes : ∀ m ∈ (Finset.univ : Finset (Fin (p + 1))), r.eval (radauRefNode p m) = 0 :=
    fun m _ ↦ by
      have hRm : R.eval (radauRefNode p m) = 0 := (Quadrature.eval_jacobiPoly_sub_prev_eq_zero_iff
        p _).mpr ⟨m, rfl⟩
      have hDm : D.eval (radauRefNode p m) = 0 := (by rw [Polynomial.eval_sub, hu_node m, sub_self])
      have hev := congrArg (Polynomial.eval (radauRefNode p m)) hdiv
      rw [Polynomial.eval_add, Polynomial.eval_mul, hRm, hDm, zero_mul, zero_add] at hev; exact hev
  have hr_eq_zero : r = 0 := by
    simpa [Lagrange.interpolate_apply] using Lagrange.eq_interpolate_of_eval_eq (fun _ ↦ (0 : ℝ))
      hinj hr_deg hr_zero_nodes
  have hD_eq : D = R * q := (by rw [← hdiv, hr_eq_zero, add_zero])
  have hq_const : q = Polynomial.C (q.coeff 0) := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hRq : (R * q).natDegree ≤ p + 1 := hD_eq ▸ hD_deg
      rw [Polynomial.natDegree_mul hRne hq0, hRdeg_nat] at hRq
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hdi_deg : (radauLagrange p i).derivative.degree < (p : WithBot ℕ) := by
    rcases eq_or_ne (radauLagrange p i).derivative 0 with hd0 | hd0
    · rw [hd0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe p
    · rw [Polynomial.degree_eq_natDegree hd0]
      have hli_ne : (radauLagrange p i).natDegree ≠ 0 := fun h0 ↦ hd0
        (Polynomial.derivative_of_natDegree_zero h0)
      exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (Polynomial.natDegree_derivative_lt hli_ne)
        (natDegree_radauLagrange_le p i))
  have horth : ∀ m : ℕ, p ≤ m → ∫ t in (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t *
      (Polynomial.jacobiPoly ℝ 0 0 m).eval t = 0 := fun m hpm ↦ by
    simpa [Polynomial.jacobiWeight_def] using Polynomial.integral_jacobiWeight_mul_poly_eq_zero
      (α := (0 : ℝ)) (β := 0) (by norm_num) (by norm_num) m
      (hdi_deg.trans_le (WithBot.coe_le_coe.mpr hpm))
  have hint_D : ∫ t in (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t * D.eval t = 0 := by
    have hfun : (fun t : ℝ ↦ (radauLagrange p i).derivative.eval t * D.eval t) = fun t : ℝ ↦
      q.coeff 0 * ((radauLagrange p i).derivative.eval t * (Polynomial.jacobiPoly ℝ 0 0 (p +
      1)).eval t - (radauLagrange p i).derivative.eval t * (Polynomial.jacobiPoly ℝ 0 0 p).eval t)
      := by
      ext t; rw [congrArg (Polynomial.eval t) (hD_eq.trans (congrArg (R * ·) hq_const))]
      simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]; ring
    have hsub_int := intervalIntegral.integral_sub (a := (-1 : ℝ)) (b := 1) (μ := volume) (f := fun
      t ↦ (radauLagrange p i).derivative.eval t * (Polynomial.jacobiPoly ℝ 0 0 (p + 1)).eval t) (g
      := fun t ↦ (radauLagrange p i).derivative.eval t * (Polynomial.jacobiPoly ℝ 0 0 p).eval t)
      (((radauLagrange p i).derivative.continuous.mul (Polynomial.jacobiPoly ℝ 0 0 (p +
      1)).continuous).intervalIntegrable _ _) (((radauLagrange p i).derivative.continuous.mul
      (Polynomial.jacobiPoly ℝ 0 0 p).continuous).intervalIntegrable _ _)
    rw [hfun, intervalIntegral.integral_const_mul, hsub_int, horth (p + 1) (Nat.le_succ p), horth p
      le_rfl, sub_zero, mul_zero]
  have hint_u_eq_G : ∫ t in (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t * u.eval t = ∫ t in
    (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t * G.eval t := by
    have hsub := intervalIntegral.integral_sub (a := (-1 : ℝ)) (b := 1) (μ := volume) (f := fun t ↦
      (radauLagrange p i).derivative.eval t * G.eval t) (g := fun t ↦ (radauLagrange p
      i).derivative.eval t * u.eval t) (((radauLagrange p i).derivative.continuous.mul
      G.continuous).intervalIntegrable _ _) (((radauLagrange p i).derivative.continuous.mul
      u.continuous).intervalIntegrable _ _)
    have heq : (∫ t in (-1 : ℝ)..1, ((radauLagrange p i).derivative.eval t * G.eval t -
      (radauLagrange p i).derivative.eval t * u.eval t)) = ∫ t in (-1 : ℝ)..1, (radauLagrange p
      i).derivative.eval t * D.eval t :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [D, mul_sub]
    linarith [hsub.symm.trans heq]
  have hibp_G := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1) (u :=
    fun t ↦ G.eval t) (u' := fun t ↦ g.eval t) (v := fun t ↦ (radauLagrange p i).eval t) (v' := fun
    t ↦ (radauLagrange p i).derivative.eval t)
    (fun t _ ↦ by simpa [hG_deriv] using G.hasDerivAt t)
    (fun t _ ↦ (radauLagrange p i).hasDerivAt t) (g.continuous.intervalIntegrable _ _)
    ((radauLagrange p i).derivative.continuous.intervalIntegrable _ _)
  have hu_one : u.eval 1 = G.eval 1 := (by simpa [radauRefNode_last] using hu_node (Fin.last p))
  have hact_G : (sdgMatrixL p *ᵥ fun m ↦ G.eval (radauRefNode p m)) i = -∫ t in (-1 : ℝ)..1,
    (radauLagrange p i).eval t * g.eval t := by
    have hc3 : (∫ t in (-1 : ℝ)..1, (radauLagrange p i).derivative.eval t * G.eval t) = ∫ t in (-1
      : ℝ)..1, G.eval t * (radauLagrange p i).derivative.eval t := by
      simp_rw [mul_comm]
    have hc4 : (∫ t in (-1 : ℝ)..1, g.eval t * (radauLagrange p i).eval t) = ∫ t in (-1 : ℝ)..1,
      (radauLagrange p i).eval t * g.eval t := (by simp_rw [mul_comm])
    simp_rw [← hu_node]
    rw [sdgMatrixL_mulVec_eval_poly_raw p hu_deg i, hint_u_eq_G, hu_one, hc3, hibp_G, hc4,
      hG_neg_one, eval_radauLagrange_one]; split_ifs <;> ring
  have hmul_entry : (sdgMatrixL p * sdgMatrixLInvAux p) i j = -(1 / radauRefWeight p j) *
    (sdgMatrixL p *ᵥ fun m ↦ G.eval (radauRefNode p m)) i := by
    simp only [Matrix.mul_apply, sdgMatrixLInvAux, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← hG_eval]; ring
  rw [hmul_entry, hact_G, integral_radauLagrange_mul, Matrix.one_apply]
  have hw := radauRefWeight_ne_zero p j; split_ifs with hij <;> [field_simp [hw]; simp]
private lemma isUnit_det_sdgMatrixL (p : ℕ) : IsUnit (sdgMatrixL p).det := by
  have hdet := congrArg Matrix.det (sdgMatrixL_mul_invAux p)
  rw [Matrix.det_mul, Matrix.det_one] at hdet; exact IsUnit.of_mul_eq_one _ hdet
/-- **Invertibility of the reference temporal DG matrix $L$** for every degree `p : ℕ`. -/
theorem isUnit_sdgMatrixL (p : ℕ) : IsUnit (sdgMatrixL p) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_sdgMatrixL p)
/-- **Exact closed-form inverse of $L$** in terms of nodal integrals of `radauLagrange`. -/
theorem sdgMatrixL_inv_apply (p : ℕ) (m j : Fin (p + 1)) : (sdgMatrixL p)⁻¹ m j = -(1 /
    radauRefWeight p j) * ∫ s in (-1 : ℝ)..radauRefNode p m, (radauLagrange p j).eval s := by
  rw [Matrix.inv_eq_right_inv (sdgMatrixL_mul_invAux p)]; rfl
theorem neg_sdgMatrixL_inv_mul_radauRefWeight (p : ℕ) (m j : Fin (p + 1)) : -((sdgMatrixL p)⁻¹ m j)
    * radauRefWeight p j = ∫ s in (-1 : ℝ)..radauRefNode p m, (radauLagrange p j).eval s := by
  rw [sdgMatrixL_inv_apply]; have hw := radauRefWeight_ne_zero p j; field_simp [hw]
theorem sdgMatrixL_mulVec_ones (p : ℕ) : sdgMatrixL p *ᵥ (fun _ : Fin (p + 1) ↦ (1 : ℝ)) = -(fun i
    ↦ (radauLagrange p i).eval (-1)) := by
  ext i; simpa using sdgMatrixL_mulVec_eval_poly p (u := 1) (by simp) i
/-- Action of `(sdgMatrixL p)⁻¹` on the left-endpoint Lagrange evaluation vector. -/
theorem sdgMatrixL_inv_mulVec_eval_neg_one (p : ℕ) : (sdgMatrixL p)⁻¹ *ᵥ (fun j ↦ (radauLagrange p
    j).eval (-1)) = -(fun _ : Fin (p + 1) ↦ (1 : ℝ)) := by
  have hleft : (sdgMatrixL p)⁻¹ * sdgMatrixL p = 1 := Matrix.nonsing_inv_mul _
    (isUnit_det_sdgMatrixL p)
  have h1 := congrArg ((sdgMatrixL p)⁻¹ *ᵥ ·) (sdgMatrixL_mulVec_ones p)
  rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec, Matrix.mulVec_neg] at h1
  exact neg_eq_iff_eq_neg.mp h1.symm
/-- The SDG sweep coefficient matrix $\tilde{L} = L_\Delta L^{-1}$. -/
def sdgMatrixLWave (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := sdgMatrixLDelta p *
    (sdgMatrixL p)⁻¹
theorem sdgMatrixLWave_def (p : ℕ) : sdgMatrixLWave p = sdgMatrixLDelta p * (sdgMatrixL p)⁻¹ := rfl
theorem isUnit_sdgMatrixLWave (p : ℕ) : IsUnit (sdgMatrixLWave p) := by
  rw [sdgMatrixLWave_def]; exact (isUnit_sdgMatrixLDelta p).mul ⟨⟨(sdgMatrixL p)⁻¹, sdgMatrixL p,
    Matrix.nonsing_inv_mul _ (isUnit_det_sdgMatrixL p), Matrix.mul_nonsing_inv _
    (isUnit_det_sdgMatrixL p)⟩, rfl⟩
theorem sdgMatrixLDelta_mulVec_zero (p : ℕ) (v : Fin (p + 1) → ℝ) : (sdgMatrixLDelta p *ᵥ v) 0 = -v
    0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · simp [sdgMatrixLDelta_apply]
  · intro j _ hj; simp only [sdgMatrixLDelta_apply]; split_ifs with h1 h2
    · exact absurd h1.symm hj
    · exact absurd h2 (Nat.zero_ne_add_one j.1)
    · exact zero_mul _
  · intro h0; exact absurd (Finset.mem_univ 0) h0
theorem sdgMatrixLDelta_mulVec_succ (p : ℕ) (v : Fin (p + 1) → ℝ) (m : Fin p) : (sdgMatrixLDelta p
    *ᵥ v) m.succ = v m.castSucc - v m.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hne : m.castSucc ≠ m.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase m.castSucc).erase m.succ, sdgMatrixLDelta p m.succ j * v j
    = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hj_succ : j ≠ m.succ := (Finset.mem_erase.mp hj).1
    have hj_cast : j ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [sdgMatrixLDelta_apply]; split_ifs with h1 h2
    · exact absurd h1.symm hj_succ
    · exact absurd (Fin.ext (by rw [Fin.val_castSucc]; rw [Fin.val_succ] at h2; omega)) hj_cast
    · exact zero_mul _
  have h1 : sdgMatrixLDelta p m.succ m.castSucc = 1 := by
    simp only [sdgMatrixLDelta_apply]; split_ifs with ha hb
    · exact absurd ha.symm hne
    · rfl
    · exfalso; exact hb (by rw [Fin.val_succ, Fin.val_castSucc])
  have h2 : sdgMatrixLDelta p m.succ m.succ = -1 := (by simp [sdgMatrixLDelta_apply])
  rw [hrest, add_zero, h1, h2]; ring
/-- Action of `sdgMatrixLWave p` on the left-endpoint Lagrange evaluation vector. -/
theorem sdgMatrixLWave_mulVec_eval_neg_one (p : ℕ) : sdgMatrixLWave p *ᵥ (fun j ↦ (radauLagrange p
    j).eval (-1)) = fun i ↦ if i.1 = 0 then 1 else 0 := by
  rw [sdgMatrixLWave_def, ← Matrix.mulVec_mulVec, sdgMatrixL_inv_mulVec_eval_neg_one]
  ext i; refine Fin.cases ?_ (fun m ↦ ?_) i
  · rw [sdgMatrixLDelta_mulVec_zero]; simp
  · rw [sdgMatrixLDelta_mulVec_succ]; simp
/-- Initial subinterval integral identity for $\tilde{L}$. -/
theorem sdgMatrixLWave_zero_mul_radauRefWeight (p : ℕ) (j : Fin (p + 1)) : sdgMatrixLWave p 0 j *
    radauRefWeight p j = ∫ s in (-1 : ℝ)..radauRefNode p 0, (radauLagrange p j).eval s := by
  have hrow : sdgMatrixLWave p 0 j = -((sdgMatrixL p)⁻¹ 0 j) := by
    simpa only [sdgMatrixLWave_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      sdgMatrixLDelta_mulVec_zero p (fun i ↦ (sdgMatrixL p)⁻¹ i j)
  rw [hrow, ← neg_sdgMatrixL_inv_mul_radauRefWeight]
/-- Consecutive subinterval integral identity for $\tilde{L}$. -/
theorem sdgMatrixLWave_succ_mul_radauRefWeight (p : ℕ) (m : Fin p) (j : Fin (p + 1)) :
    sdgMatrixLWave p m.succ j * radauRefWeight p j = ∫ s in radauRefNode p m.castSucc..radauRefNode
    p m.succ, (radauLagrange p j).eval s := by
  have hrow : sdgMatrixLWave p m.succ j = (sdgMatrixL p)⁻¹ m.castSucc j - (sdgMatrixL p)⁻¹ m.succ j
    := by
    simpa only [sdgMatrixLWave_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      sdgMatrixLDelta_mulVec_succ p (fun i ↦ (sdgMatrixL p)⁻¹ i j) m
  have hdiff : sdgMatrixLWave p m.succ j * radauRefWeight p j = (-((sdgMatrixL p)⁻¹ m.succ j) *
    radauRefWeight p j) - (-((sdgMatrixL p)⁻¹ m.castSucc j) * radauRefWeight p j) :=
    (by rw [hrow]; ring)
  rw [hdiff, neg_sdgMatrixL_inv_mul_radauRefWeight, neg_sdgMatrixL_inv_mul_radauRefWeight]
  exact intervalIntegral.integral_interval_sub_left ((radauLagrange p
    j).continuous.intervalIntegrable _ _) ((radauLagrange p j).continuous.intervalIntegrable _ _)
/-! ### 3. Guillou–Soulé / Alekseev–Gröbner Collocation Superconvergence -/
section CollocationSuperconvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma contDiffOn_of_hasDerivAt_ode {f : ℝ → E → E} {y : ℝ → E} {a b : ℝ} (hab : a < b) {N :
    ℕ} (hf : ContDiff ℝ N (Function.uncurry f)) (hode : ∀ t ∈ Set.Icc a b, HasDerivAt y (f t (y t))
    t) : ContDiffOn ℝ (N + 1) y (Set.Icc a b) := by
  let I := Set.Icc a b; have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ y I := fun t ht ↦ (hode t
    ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (derivWithin y I) (fun t ↦ Function.uncurry f (t, y t)) I := fun t ht ↦
    (hode t ht).hasDerivWithinAt.derivWithin (hu t ht)
  suffices hall : ∀ k ≤ N + 1, ContDiffOn ℝ k y I from hall (N + 1) le_rfl
  intro k; induction k with
  | zero => exact fun _ ↦ contDiffOn_zero.mpr hdiff.continuousOn
  | succ m ih =>
    intro hm
    have hf_m : ContDiff ℝ m (Function.uncurry f) := hf.of_le
      (by exact_mod_cast Nat.le_of_lt_succ hm)
    exact (contDiffOn_succ_iff_derivWithin hu).mpr ⟨hdiff, by simp,
      (hf_m.comp_contDiffOn (contDiffOn_id.prodMk (ih (Nat.le_of_succ_le hm)))).congr hderiv_eq⟩
private lemma iteratedDerivWithin_nodalReconstruct_affine {M : ℕ} {t₀ h : ℝ} (hh : 0 < h) (ξ : Fin
    (M + 1) → ℝ) (V : Fin (M + 1) → E) (m : ℕ) {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + h)) :
    iteratedDerivWithin m (Lagrange.nodalReconstruct (fun j ↦ t₀ + h * ξ j) V) (Set.Icc t₀ (t₀ +
    h)) s = (h⁻¹ ^ m) • ∑ j : Fin (M + 1), (Polynomial.derivative^[m] (Lagrange.basis Finset.univ ξ
    j)).eval ((s - t₀) / h) • V j := by
  let F : (Fin (M + 1) → ℝ[X]) → ℝ → E := fun q τ ↦ ∑ j : Fin (M + 1), (q j).eval ((τ - t₀) / h) •
    V j
  have hF_smooth : ∀ q, ContDiff ℝ ∞ (F q) := fun q ↦ ContDiff.sum fun j _ ↦ ((poly_eval_contDiff
    (q j) ∞).comp ((contDiff_id.sub contDiff_const).div_const h)).smul contDiff_const
  have hF_deriv : ∀ q, deriv (F q) = fun τ ↦ h⁻¹ • F (fun j ↦ (q j).derivative) τ := fun q ↦ by
    ext τ; refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (((q j).hasDerivAt ((τ - t₀) /
      h)).comp τ (((hasDerivAt_id τ).sub_const t₀).div_const h)).smul_const (V j)).congr_deriv ?_
      |>.deriv
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; ring
  have hF_iter : ∀ (k : ℕ) (q : Fin (M + 1) → ℝ[X]) (τ : ℝ), iteratedDeriv k (F q) τ = (h⁻¹ ^ k) •
    F (fun j ↦ Polynomial.derivative^[k] (q j)) τ := by
    intro k; induction k with
    | zero => intro q τ; simp [F]
    | succ k ih =>
      intro q τ; rw [iteratedDeriv_succ', hF_deriv q, show (fun x ↦ h⁻¹ • F (fun j ↦ (q
        j).derivative) x) = h⁻¹ • F (fun j ↦ (q j).derivative) from rfl,
        iteratedDeriv_const_smul_field, ih (fun j ↦ (q j).derivative) τ, smul_smul, pow_succ']
      simp only [F, Function.iterate_succ_apply]
  have hfun_eq : Lagrange.nodalReconstruct (fun j ↦ t₀ + h * ξ j) V = F (fun j ↦ Lagrange.basis
    Finset.univ ξ j) := funext fun τ ↦ by
    simp only [Lagrange.nodalReconstruct_apply, F]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hτ : τ = t₀ + h * ((τ - t₀) / h) := (by field_simp [hh.ne']; ring)
    conv_lhs => rw [hτ, Lagrange.eval_basis_affine hh.ne' j ((τ - t₀) / h)]
  rw [hfun_eq, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) ((hF_smooth
    _).contDiffAt.of_le (coe_le_infty m)) hs, hF_iter]
private lemma iteratedDerivWithin_taylorWithinEval {g : ℝ → E} {a b : ℝ} (hab : a < b) (n : ℕ) {m :
    ℕ} (hm : m ≤ n) {s : ℝ} (hs : s ∈ Set.Icc a b) : iteratedDerivWithin m (taylorWithinEval g n
    (Set.Icc a b) a) (Set.Icc a b) s = taylorWithinEval (iteratedDerivWithin m g (Set.Icc a b)) (n
    - m) (Set.Icc a b) a s := by
  induction m generalizing g n s with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hcongr : Set.EqOn (derivWithin (taylorWithinEval g (k + 1) (Set.Icc a b) a) (Set.Icc a b))
      (taylorWithinEval (derivWithin g (Set.Icc a b)) k (Set.Icc a b) a) (Set.Icc a b) := fun x hx
      ↦ (hasDerivAt_taylorWithinEval_succ g k).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x
      hx)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hcongr hs, ih k
      (Nat.le_of_succ_le_succ hm) hs, Nat.succ_sub_succ_eq_sub, ← iteratedDerivWithin_succ']
private lemma nodalReconstruct_taylorWithinEval_eq {M n : ℕ} (hn : n ≤ M) {t₀ h : ℝ} (hh : h ≠ 0)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (g : ℝ → E) (S : Set ℝ) (τ : ℝ) :
    Lagrange.nodalReconstruct (fun j ↦ t₀ + h * ξ j) (fun j ↦ taylorWithinEval g n S t₀ (t₀ + h * ξ
    j)) τ = taylorWithinEval g n S t₀ τ := by
  let nodes : Fin (M + 1) → ℝ := fun j ↦ t₀ + h * ξ j
  have hnodes_inj : Function.Injective nodes := fun _ _ hij ↦ hξ (mul_left_cancel₀ hh
    (add_left_cancel hij))
  simp only [taylor_within_apply, Lagrange.nodalReconstruct_apply, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  let pk : ℝ[X] := Polynomial.C ((k.factorial : ℝ)⁻¹) * (Polynomial.X - Polynomial.C t₀) ^ k
  have hpk_deg : pk.natDegree ≤ M := (Polynomial.natDegree_C_mul_le _ _).trans (by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn)
  have hpk_eval : ∀ x : ℝ, pk.eval x = (k.factorial : ℝ)⁻¹ * (x - t₀) ^ k := fun x ↦ by simp [pk]
  simp_rw [← hpk_eval, smul_smul, ← Finset.sum_smul]; congr 1
  simpa [Lagrange.nodalReconstruct_apply, smul_eq_mul] using Lagrange.nodalReconstruct_eval_poly
    hnodes_inj hpk_deg τ
private def lagrangeDerivSup {M : ℕ} (ξ : Fin (M + 1) → ℝ) (m : ℕ) : ℝ := ∑ j : Fin (M + 1), sSup
    ((fun σ : ℝ ↦ |(Polynomial.derivative^[m] (Lagrange.basis Finset.univ ξ j)).eval σ|) '' Set.Icc
    0 1)
private lemma sum_abs_iterate_derivative_basis_le {M : ℕ} (ξ : Fin (M + 1) → ℝ) (m : ℕ) {σ : ℝ} (hσ
    : σ ∈ Set.Icc (0 : ℝ) 1) : ∑ j : Fin (M + 1), |(Polynomial.derivative^[m] (Lagrange.basis
    Finset.univ ξ j)).eval σ| ≤ lagrangeDerivSup ξ m := Finset.sum_le_sum fun j _ ↦
    ((Polynomial.derivative^[m] (Lagrange.basis Finset.univ ξ j)).continuous.continuousOn.abs
    ).le_sSup_image_Icc hσ
private lemma lagrangeDerivSup_nonneg {M : ℕ} (ξ : Fin (M + 1) → ℝ) (m : ℕ) : 0 ≤ lagrangeDerivSup
    ξ m := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (sum_abs_iterate_derivative_basis_le ξ
    m (Set.left_mem_Icc.mpr zero_le_one))
private lemma norm_iteratedFDerivWithin_graph_le {N : ℕ} {a b Bw : ℝ} (hab : a < b) {w : ℝ → E} (hw
    : ContDiffOn ℝ N w (Set.Icc a b)) (hBw : ∀ i ≤ N, ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin i w
    (Set.Icc a b) s‖ ≤ Bw) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ‖iteratedFDerivWithin ℝ i (fun t ↦ (t, w t)) (Set.Icc a b) s‖ ≤ (1 + max Bw 0) ^ i := by
  let I := Set.Icc a b; have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  let inlL : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  let inrL : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hinl_norm : ‖inlL‖ ≤ 1 :=
    inlL.opNorm_le_bound zero_le_one fun x ↦ by simp [inlL, Prod.norm_def]
  have hinr_norm : ‖inrL‖ ≤ 1 :=
    inrL.opNorm_le_bound zero_le_one fun v ↦ by simp [inrL, Prod.norm_def]
  have hfun : (fun t : ℝ ↦ (t, w t)) = ⇑inlL + (⇑inrL ∘ w) := (by ext t <;> simp [inlL, inrL])
  have hf1_cd : ContDiffWithinAt ℝ i inlL I s := inlL.contDiff.contDiffWithinAt
  have hf2_cd : ContDiffWithinAt ℝ i (inrL ∘ w) I s := inrL.contDiff.contDiffWithinAt.comp s
    ((hw.of_le (by exact_mod_cast hiN)) s hs) (Set.mapsTo_univ _ _)
  have hinl_bound : ‖iteratedFDerivWithin ℝ i inlL I s‖ ≤ 1 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu inlL.contDiff.contDiffAt hs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [iteratedDeriv_one, inlL.hasDerivAt.deriv]
      simpa using le_trans (inlL.le_opNorm 1) (by simpa using hinl_norm)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      have hderiv_inl : deriv inlL = fun _ ↦ inlL 1 := funext fun _ ↦ inlL.hasDerivAt.deriv
      rw [iteratedDeriv_succ', hderiv_inl, iteratedDeriv_const]; simp
  have hinr_bound : ‖iteratedFDerivWithin ℝ i (inrL ∘ w) I s‖ ≤ max Bw 0 :=
    (inrL.norm_iteratedFDerivWithin_comp_left ((hw.of_le (by exact_mod_cast hiN)) s hs) hu hs
      le_rfl).trans <| by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      exact (mul_le_mul_of_nonneg_right hinr_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact (hBw i hiN s hs).trans (le_max_left _ _))
  rw [hfun, iteratedFDerivWithin_add_apply hf1_cd hf2_cd hu hs]
  exact (norm_add_le _ _).trans ((add_le_add hinl_bound hinr_bound).trans (le_self_pow₀
    (le_add_of_nonneg_right (le_max_right _ _)) (by omega)))
private lemma norm_iteratedFDerivWithin_comp_graph_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {N k : ℕ} {a b BF Bw : ℝ} (hab : a < b) (hk : k ≤ N) (hBF0 : 0 ≤ BF) (hBw0 :
    0 ≤ Bw) {Φ : ℝ × E → F} (hΦ_cd : ContDiff ℝ N Φ) (hΦ_b : ∀ i ≤ N, ∀ p : ℝ × E, ‖iteratedFDeriv
    ℝ i Φ p‖ ≤ BF) {w : ℝ → E} (hw_cd : ContDiffOn ℝ N w (Set.Icc a b)) (hw_b : ∀ i ≤ N, ∀ s ∈
    Set.Icc a b, ‖iteratedDerivWithin i w (Set.Icc a b) s‖ ≤ Bw) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ‖iteratedFDerivWithin ℝ k (Φ ∘ fun t ↦ (t, w t)) (Set.Icc a b) s‖ ≤ (N.factorial : ℝ) * BF * (1
    + Bw) ^ N := by
  have hcomp := norm_iteratedFDerivWithin_comp_le (N := N) hΦ_cd.contDiffOn (contDiffOn_id.prodMk
    hw_cd) (by exact_mod_cast hk) uniqueDiffOn_univ (uniqueDiffOn_Icc hab) (Set.mapsTo_univ _ _) hs
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hΦ_b i (hi.trans hk) _)
    (fun i hi1 hi ↦ by simpa [max_eq_left hBw0] using
      norm_iteratedFDerivWithin_graph_le hab hw_cd hw_b hi1 (hi.trans hk) hs)
  have hk_fac : (k.factorial : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hk)
  have hpow : (1 + Bw) ^ k ≤ (1 + Bw) ^ N := pow_le_pow_right₀ (by linarith) hk
  exact hcomp.trans (by gcongr)
private lemma norm_quadRem_le {f : ℝ → E → E} {Bf : ℝ} (hf_smooth : ContDiff ℝ 2 (Function.uncurry
    f)) (hf_bound : ∀ k ≤ 2, ∀ p : ℝ × E, ‖iteratedFDeriv ℝ k (Function.uncurry f) p‖ ≤ Bf) (s : ℝ)
    (y u : E) : ‖f s u - f s y - fderiv ℝ (f s) y (u - y)‖ ≤ 2 * Bf * ‖u - y‖ ^ 2 := by
  let v := u - y; let γ : ℝ → ℝ × E := fun θ ↦ (s, y + θ • v)
  let ψ : ℝ → E := Function.uncurry f ∘ γ
  have hγ_smooth : ContDiff ℝ 2 γ := contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul
    contDiff_const))
  have hψ_smooth : ContDiff ℝ 2 ψ := hf_smooth.comp hγ_smooth
  have hψ0 : ψ 0 = f s y := (by simp [ψ, γ]); have hψ1 : ψ 1 = f s u := (by simp [ψ, γ, v])
  have hfs_diff : DifferentiableAt ℝ (f s) y := ((hf_smooth.differentiable
    (by norm_num)).differentiableAt (x := (s, y))).comp y ((differentiableAt_const s).prodMk
    differentiableAt_id)
  have hψ_deriv0 : derivWithin ψ (Set.Icc 0 1) 0 = fderiv ℝ (f s) y v := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ y + θ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hfs_at : HasFDerivAt (f s) (fderiv ℝ (f s) y) (y + (0 : ℝ) • v) := by
      simpa using hfs_diff.hasFDerivAt
    exact (hfs_at.comp_hasDerivAt 0 hlin).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc
      zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one))
  have htaylor1 : taylorWithinEval ψ 1 (Set.Icc 0 1) 0 1 = f s y + fderiv ℝ (f s) y v := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hψ0, iteratedDerivWithin_one, hψ_deriv0]
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (0, v) θ := fun θ ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ y + x • v) v θ := by
      simpa using ((hasDerivAt_id θ).smul_const v).const_add y
    simpa using ((hasFDerivAt_const s θ).prodMk h2.hasFDerivAt).hasDerivAt
  have hψ2_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 ψ (Set.Icc 0 1) θ‖ ≤ 2 * Bf *
    ‖v‖ ^ 2 := fun θ hθ ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hψ_smooth.contDiffAt
      hθ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hγ_b : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i γ θ‖ ≤ ‖v‖ ^ i := fun i hi1 hi2 ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [iteratedDeriv_one, (hγ_deriv θ).deriv, pow_one]; simp [Prod.norm_def]
      · rw [iteratedDeriv_succ', show deriv γ = fun _ ↦ (0, v) from funext fun x ↦ (hγ_deriv
          x).deriv, iteratedDeriv_one, deriv_const, norm_zero]
        exact pow_nonneg (norm_nonneg v) 2
    simpa [Nat.factorial_two, mul_assoc] using norm_iteratedFDeriv_comp_le hf_smooth hγ_smooth
      le_rfl θ (fun i hi ↦ hf_bound i hi (γ θ)) hγ_b
  have hrem := taylor_mean_remainder_bound hψ_smooth.contDiffOn
    (Set.right_mem_Icc.mpr zero_le_one) hψ2_bound
  rw [hψ1, htaylor1, sub_add_eq_sub_sub] at hrem
  exact hrem.trans_eq (by simp only [v, Nat.factorial_one, Nat.cast_one]; ring)
section Complete
variable [CompleteSpace E]
private def propagatorDerivBound (Bf BM : ℝ) : ℕ → ℝ
  | 0 => Real.exp Bf
  | k + 1 => ∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * propagatorDerivBound Bf BM i.1 * BM
termination_by k => k
decreasing_by exact i.isLt
private lemma propagatorDerivBound_nonneg {Bf BM : ℝ} (hBM : 0 ≤ BM) : ∀ k : ℕ, 0 ≤
    propagatorDerivBound Bf BM k
  | 0 => by rw [propagatorDerivBound]; exact Real.exp_nonneg Bf
  | k + 1 => by
      rw [propagatorDerivBound]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (propagatorDerivBound_nonneg hBM i.1)) hBM
termination_by k => k
decreasing_by exact i.isLt
private lemma contDiffOn_and_norm_propagator_le {d : ℕ} {t₀ h Bf BM : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hBM0 : 0 ≤ BM) {M_lin : ℝ → E →L[ℝ] E} (hM_cd : ContDiffOn ℝ (d + 1) M_lin (Set.Icc t₀ (t₀ +
    h))) (hM_0 : ∀ s ∈ Set.Icc t₀ (t₀ + h), ‖M_lin s‖ ≤ Bf) (hM_b : ∀ j ≤ d + 1, ∀ s ∈ Set.Icc t₀
    (t₀ + h), ‖iteratedFDerivWithin ℝ j M_lin (Set.Icc t₀ (t₀ + h)) s‖ ≤ BM) :
    let hab : t₀ ≤ t₀ + h := (by linarith)
    let R : ℝ → E →L[ℝ] E := TauCeti.linearPropagator (TauCeti.extendIcc t₀ (t₀ + h) hab M_lin) (t₀
      + h)
    ContDiffOn ℝ (d + 1) R (Set.Icc t₀ (t₀ + h)) ∧ (∀ s ∈ Set.Icc t₀ (t₀ + h), ‖R s‖ ≤ Real.exp Bf)
      ∧ (∀ k ≤ d + 1, ∀ s ∈ Set.Icc t₀ (t₀ + h), ‖iteratedFDerivWithin ℝ k R (Set.Icc t₀ (t₀ + h))
      s‖ ≤ propagatorDerivBound Bf BM k) := by
  intro hab R; let I := Set.Icc t₀ (t₀ + h); have hab_lt : t₀ < t₀ + h := (by linarith)
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab_lt
  let M_ext := TauCeti.extendIcc t₀ (t₀ + h) hab M_lin
  have hM_contOn : ContinuousOn M_lin I := hM_cd.continuousOn
  have hM_ext_cont : Continuous M_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hM_contOn
  have hR_bound0 : ∀ s ∈ I, ‖R s‖ ≤ Real.exp Bf := fun s hs ↦ by
    let p_shift : ℝ → E →L[ℝ] E := fun u ↦ M_ext (t₀ + h - u)
    have hp_cont : Continuous p_shift := hM_ext_cont.comp (continuous_const.sub continuous_id)
    let Φ : ℝ → E →L[ℝ] E := fun τ ↦ R (t₀ + h - τ)
    have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (Φ τ * p_shift τ) τ := fun τ ↦ by
      have h1 := TauCeti.hasDerivAt_linearPropagator_right hM_ext_cont (t₀ + h) (t₀ + h - τ)
      have h2 : HasDerivAt (fun u : ℝ ↦ t₀ + h - u) (-1) τ := ((hasDerivAt_const τ (t₀ + h)).sub
        (hasDerivAt_id τ)).congr_deriv (by ring)
      refine (h1.scomp τ h2).congr_deriv ?_
      change (-1 : ℝ) • (-(Φ τ * p_shift τ)) = Φ τ * p_shift τ; rw [neg_one_smul, neg_neg]
    have hΦ_eq : Φ (t₀ + h - s) = TauCeti.dysonSeries p_shift (t₀ + h - s) := by
      rw [TauCeti.eq_mul_dysonSeries hp_cont hΦ_deriv (t₀ + h - s)]
      have hΦ0 : Φ 0 = 1 := by
        change R (t₀ + h - 0) = 1; rw [sub_zero]
        exact TauCeti.linearPropagator_self hM_ext_cont (t₀ + h)
      rw [hΦ0, one_mul]
    have hp_norm : ∀ u : ℝ, |u| ≤ 1 → ‖p_shift u‖ ≤ Bf := fun u _ ↦ by
      change ‖TauCeti.extendIcc t₀ (t₀ + h) hab M_lin (t₀ + h - u)‖ ≤ Bf
      rw [TauCeti.extendIcc_apply]; exact hM_0 _ (Set.projIcc t₀ (t₀ + h) hab (t₀ + h - u)).2
    have hτ_le : |t₀ + h - s| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1, hh1]
    have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hM_0 t₀ (Set.left_mem_Icc.mpr hab))
    have hterm : ∀ n : ℕ, ‖TauCeti.dysonTerm p_shift n (t₀ + h - s)‖ ≤ Bf ^ n / (n.factorial : ℝ) :=
      fun n ↦ (TauCeti.norm_dysonTerm_le hp_norm n hτ_le).trans <| by
        have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        calc ‖(1 : E →L[ℝ] E)‖ * (Bf * |t₀ + h - s|) ^ n / (n.factorial : ℝ)
            ≤ 1 * (Bf * 1) ^ n / (n.factorial : ℝ) := (by gcongr)
          _ = Bf ^ n / (n.factorial : ℝ) := (by ring)
    have hsum_norm : Summable (fun n ↦ ‖TauCeti.dysonTerm p_shift n (t₀ + h - s)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (Real.summable_pow_div_factorial Bf)
    rw [show R s = Φ (t₀ + h - s) by simp [Φ], hΦ_eq,
      ← (TauCeti.hasSum_dysonSeries hp_cont (t₀ + h - s)).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans ((Summable.tsum_le_tsum hterm hsum_norm
      (Real.summable_pow_div_factorial Bf)).trans_eq
      (by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]))
  have hR_diff : DifferentiableOn ℝ R I := fun s hs ↦
    (TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right hab hM_contOn (t₀ + h)
    hs).differentiableWithinAt
  have hR_deriv_eq : Set.EqOn (derivWithin R I) (fun s ↦ -(R s * M_lin s)) I := fun s hs ↦
    (TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right hab hM_contOn (t₀ + h)
    hs).derivWithin (hu s hs)
  have hind : ∀ k ≤ d + 1, ContDiffOn ℝ k R I ∧ ∀ j ≤ k, ∀ s ∈ I, ‖iteratedFDerivWithin ℝ j R I s‖
    ≤ propagatorDerivBound Bf BM j := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨contDiffOn_zero.mpr hR_diff.continuousOn, fun j hj s hs ↦ ?_⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      rw [propagatorDerivBound, norm_iteratedFDerivWithin_zero]; exact hR_bound0 s hs
    | succ k ih =>
      intro hk; obtain ⟨hR_k, hR_bk⟩ := ih (Nat.le_of_succ_le hk)
      have hM_k : ContDiffOn ℝ k M_lin I := hM_cd.of_le (by exact_mod_cast Nat.le_of_succ_le hk)
      refine ⟨(contDiffOn_succ_iff_derivWithin hu).mpr
        ⟨hR_diff, by simp, (hR_k.mul hM_k).neg.congr hR_deriv_eq⟩, fun j hj s hs ↦ ?_⟩
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact hR_bk j hjk s hs
      · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_succ', ←
          norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedFDerivWithin_congr
          hR_deriv_eq hs, show (fun σ ↦ -(R σ * M_lin σ)) = -(fun σ ↦ R σ * M_lin σ) from rfl,
          iteratedFDerivWithin_neg_apply hu hs, norm_neg, propagatorDerivBound]
        refine (norm_iteratedFDerivWithin_mul_le hR_k hM_k hu hs le_rfl).trans ?_
        rw [← Fin.sum_univ_eq_sum_range _ (k + 1)]; refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hR_bk i.1 (Nat.lt_succ_iff.mp i.isLt) s hs)
          (Nat.cast_nonneg _)) (hM_b (k - i.1) ((Nat.sub_le k i.1).trans (Nat.le_of_succ_le hk)) s
          hs) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (propagatorDerivBound_nonneg hBM0
          i.1))
  obtain ⟨hcd, hb⟩ := hind (d + 1) le_rfl; exact ⟨hcd, hR_bound0, hb⟩
private lemma collocation_step_half {s : ℕ} (T : ButcherTableau s) {L' h : ℝ} (hh : 0 < h) (hL' : 0
    ≤ L') (hh_le : h ≤ 1 / (2 * (T.rowSumNorm * L' + 1))) : h * T.rowSumNorm * L' ≤ 1 / 2 := by
  have hden : 0 < T.rowSumNorm * L' + 1 := (by have := T.rowSumNorm_nonneg; positivity)
  calc h * T.rowSumNorm * L'
      ≤ h * (T.rowSumNorm * L' + 1) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hh.le
    _ ≤ 1 / (2 * (T.rowSumNorm * L' + 1)) * (T.rowSumNorm * L' + 1) :=
        mul_le_mul_of_nonneg_right hh_le hden.le
    _ = 1 / 2 := (by field_simp [hden.ne'])
/-- **Guillou–Soulé / Alekseev–Gröbner Banach-Space Collocation Superconvergence Theorem**: for `(M
+ 1)`-stage collocation on pairwise distinct nodes `ξ : Fin (M + 1) → ℝ` in `[0, 1]` whose
interpolatory quadrature rule is exact of degree `d` (`M ≤ d ≤ 2 * M + 2`), if `f : ℝ → E → E` is
`C^{d+2}` with state Lipschitz constant `L` and global Fréchet derivative bound `Bf` up to order `d
+ 2`, then there exist `h₀ > 0` and `C ≥ 0` (depending only on `M, d, ξ, L, Bf, By`) such that for
every `t₀`, `h ∈ (0, h₀]`, exact ODE trajectory `y` with derivatives bounded by `By` up to order `d
+ 2`, and stage solution `Y`, `‖(collocation ξ).stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C *
h ^ (d + 2)`. -/
theorem norm_collocation_stageOut_superconvergence_le {M d : ℕ} (hMd : M ≤ d) (hd : d ≤ 2 * M + 2)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j : Fin (M + 1), ξ j ∈ Set.Icc (0
    : ℝ) 1) (hQ : (Quadrature.interpolatoryUnitRule ξ).IsExactOfDegree d) {f : ℝ → E → E}
    (hf_smooth : ContDiff ℝ (d + 2) (Function.uncurry f)) {L Bf By : ℝ} (hf_lip : ∀ (t : ℝ) (u v :
    E), ‖f t u - f t v‖ ≤ L * ‖u - v‖) (hf_bound : ∀ k ≤ d + 2, ∀ p : ℝ × E, ‖iteratedFDeriv ℝ k
    (Function.uncurry f) p‖ ≤ Bf) : ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin (M + 1) →
    E), h ∈ Set.Ioc 0 h₀ → (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t) → (∀ k ≤ d + 2,
    ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t‖ ≤ By) →
    (ButcherTableau.collocation ξ).IsStageSolutionNonauto f t₀ h (y t₀) Y →
    ‖(ButcherTableau.collocation ξ).stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * h ^ (d + 2)
    := by
  let L' := max L 0; let Bf' := max Bf 0; let By' := max By 0
  have hL' : 0 ≤ L' := le_max_right L 0; have hBf' : 0 ≤ Bf' := le_max_right Bf 0
  have hBy' : 0 ≤ By' := le_max_right By 0
  let h₀ : ℝ := min 1 (1 / (2 * ((ButcherTableau.collocation ξ).rowSumNorm * L' + 1)))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one
    (by have := (ButcherTableau.collocation ξ).rowSumNorm_nonneg; positivity)
  let Λ_max : ℝ := ∑ m ∈ Finset.range (M + 1), lagrangeDerivSup ξ m
  have hΛ_max_nn : 0 ≤ Λ_max := Finset.sum_nonneg fun m _ ↦ lagrangeDerivSup_nonneg ξ m
  let C_stage : ℝ := 2 * (By' / ((M + 1).factorial : ℝ))
  let C_err : ℝ := lagrangeDerivSup ξ 0 * L' * C_stage + By' / ((M + 1).factorial : ℝ)
  let C_u : ℝ := (By' + C_err) + ((M + 1 : ℝ) * By' + Λ_max * (By' / (M.factorial : ℝ) + L' *
    C_stage))
  have hC_stage_nn : 0 ≤ C_stage := (by positivity)
  have hC_err_nn : 0 ≤ C_err := (by have := lagrangeDerivSup_nonneg ξ 0; positivity)
  have hC_u_nn : 0 ≤ C_u := (by positivity); let D_y : ℝ := 1 + By'; let D_u : ℝ := 1 + C_u
  let B_M : ℝ := ((d + 1).factorial : ℝ) * Bf' * D_y ^ (d + 1)
  let B_def : ℝ := C_u + ((d + 1).factorial : ℝ) * Bf' * D_u ^ (d + 1)
  have hB_M_nn : 0 ≤ B_M := (by positivity); have hB_def_nn : 0 ≤ B_def := (by positivity)
  let B_prod : ℝ := ∑ i ∈ Finset.range (d + 2), ((d + 1).choose i : ℝ) * propagatorDerivBound Bf'
    B_M i * B_def
  have hB_prod_nn : 0 ≤ B_prod := Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (propagatorDerivBound_nonneg hB_M_nn i)) hB_def_nn
  let C_total : ℝ := (1 + (Quadrature.interpolatoryUnitRule ξ).weightNorm) * B_prod / ((d +
    1).factorial : ℝ) + Real.exp Bf' * (2 * Bf' * C_err ^ 2)
  have hC_total_nn : 0 ≤ C_total := by
    have := (Quadrature.interpolatoryUnitRule ξ).weightNorm_nonneg; positivity
  refine ⟨h₀, hh₀_pos, C_total, hC_total_nn, fun t₀ h y Y hh hode hy_b hY ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hab : t₀ < t₀ + h := (by linarith)
  let I := Set.Icc t₀ (t₀ + h); have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hstep := collocation_step_half (ButcherTableau.collocation ξ) hh_pos hL' (hh.2.trans
    (min_le_right _ _))
  have hy_cd : ContDiffOn ℝ (d + 2) y I :=
    (contDiffOn_of_hasDerivAt_ode hab hf_smooth hode).of_le (by exact_mod_cast Nat.le_succ (d + 2))
  have hy_cd_M : ContDiffOn ℝ (M + 2) y I := hy_cd.of_le
    (by exact_mod_cast Nat.add_le_add_right hMd 2)
  have hy_b' : ∀ k ≤ d + 2, ∀ s ∈ I, ‖iteratedDerivWithin k y I s‖ ≤ By' := fun k hk s hs ↦ (hy_b k
    hk s hs).trans (le_max_left By 0)
  have hf_nodes : ∀ j : Fin (M + 1), ∀ u v : E, ‖f (t₀ + h * ξ j) u - f (t₀ + h * ξ j) v‖ ≤ L' * ‖u
    - v‖ := fun _ u v ↦ (hf_lip _ u v).trans (mul_le_mul_of_nonneg_right (le_max_left L 0)
    (norm_nonneg _))
  -- Step 1: Stage and collocation polynomial error O(h^{M+2})
  let nodes := fun j ↦ t₀ + h * ξ j
  have hnodes_mem : ∀ j, nodes j ∈ I := fun j ↦
    ⟨by nlinarith [(hξ_mem j).1], by nlinarith [(hξ_mem j).2]⟩
  have hnodes_inj : Function.Injective nodes := fun _ _ hij ↦
    hξ (mul_left_cancel₀ hh_pos.ne' (add_left_cancel hij))
  let Yex := fun j ↦ y (nodes j); let K := fun j ↦ f (nodes j) (Y j)
  let Kex := fun j ↦ f (nodes j) (Yex j)
  let u_coll := ButcherTableau.collocationPoly t₀ h ξ (y t₀) K
  have hY_err : ‖Y - Yex‖ ≤ C_stage * h ^ (M + 2) :=
    (ButcherTableau.norm_collocation_stage_sub_exact_le hξ hξ_mem hh_pos hy_cd_M hode (fun s hs ↦
      hy_b' (M + 2) (Nat.add_le_add_right hMd 2) s hs) hf_nodes hL' (by norm_num : (1 / 2 : ℝ) < 1)
      hstep hY).trans_eq (by simp only [C_stage]; ring)
  have hK_err : ‖K - Kex‖ ≤ L' * C_stage * h ^ (M + 2) := (pi_norm_le_iff_of_nonneg
    (by positivity)).mpr fun j ↦ (hf_nodes j (Y j) (Yex j)).trans ((mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (Y - Yex) j) hL').trans
    ((mul_le_mul_of_nonneg_left hY_err hL').trans_eq (by ring)))
  let g := derivWithin y I
  have hg_cd_M : ContDiffOn ℝ (M + 1) g I := hy_cd_M.derivWithin hu (by norm_cast)
  have hg_b_M : ∀ s ∈ I, ‖iteratedDerivWithin (M + 1) g I s‖ ≤ By' := fun s hs ↦ by
    rw [← iteratedDerivWithin_succ']; exact hy_b' (M + 2) (Nat.add_le_add_right hMd 2) s hs
  have hKex_eq_g : Kex = fun j ↦ g (nodes j) := funext fun j ↦
    ((hode (nodes j) (hnodes_mem j)).hasDerivWithinAt.derivWithin (hu _ (hnodes_mem j))).symm
  let e := fun s ↦ u_coll s - y s
  have he_bound : ∀ s ∈ I, ‖e s‖ ≤ C_err * h ^ (M + 2) := fun s hs ↦ by
    have hsub_s : Set.uIcc t₀ s ⊆ I := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hftc_y : (∫ τ in t₀..s, g τ) = y s - y t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ (hode τ (hsub_s hτ)).congr_deriv
        ((hode τ (hsub_s hτ)).hasDerivWithinAt.derivWithin (hu τ (hsub_s hτ))).symm)
        (hg_cd_M.continuousOn.mono hsub_s).intervalIntegrable
    have he_int : e s = ∫ τ in t₀..s, (Lagrange.nodalReconstruct nodes K τ - g τ) := by
      rw [intervalIntegral.integral_sub ((Lagrange.contDiff_nodalReconstruct nodes K
        0).continuous.intervalIntegrable _ _) (hg_cd_M.continuousOn.mono hsub_s).intervalIntegrable,
        hftc_y]; simp only [e, u_coll, ButcherTableau.collocationPoly_apply]; abel
    have hslope_diff : ∀ τ ∈ Set.uIoc t₀ s,
        ‖Lagrange.nodalReconstruct nodes K τ - g τ‖ ≤ C_err * h ^ (M + 1) := fun τ hτ ↦ by
      rw [Set.uIoc_of_le hs.1] at hτ; have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.trans hs.2⟩
      have hsplit_K : Lagrange.nodalReconstruct nodes K τ - g τ = Lagrange.nodalReconstruct nodes
          (K - Kex) τ + (Lagrange.nodalReconstruct nodes Kex τ - g τ) := by
        simp only [Lagrange.nodalReconstruct_apply, Pi.sub_apply, smul_sub,
          Finset.sum_sub_distrib]; abel
      have hσ : (τ - t₀) / h ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hτI.1]) hh_pos.le, (div_le_one hh_pos).mpr (by linarith [hτI.2])⟩
      have hτ_aff : τ = t₀ + h * ((τ - t₀) / h) := (by field_simp [hh_pos.ne']; ring)
      have h1 : ‖Lagrange.nodalReconstruct nodes (K - Kex) τ‖ ≤
          lagrangeDerivSup ξ 0 * L' * C_stage * h ^ (M + 1) := by
        conv_lhs => rw [hτ_aff, Lagrange.nodalReconstruct_affine hh_pos.ne']
        have hleb : Lagrange.lebesgueSum ξ ((τ - t₀) / h) ≤ lagrangeDerivSup ξ 0 := by
          simpa [Lagrange.lebesgueSum_apply] using sum_abs_iterate_derivative_basis_le ξ 0 hσ
        have hpow : h ^ (M + 2) ≤ h ^ (M + 1) := pow_le_pow_of_le_one hh_pos.le hh1 (Nat.le_succ _)
        exact (Lagrange.norm_nodalReconstruct_le _ _ _).trans
          ((mul_le_mul hleb hK_err (norm_nonneg _) (lagrangeDerivSup_nonneg ξ 0)).trans
            ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
              (lagrangeDerivSup_nonneg ξ 0)).trans_eq (by ring)))
      have h2 : ‖Lagrange.nodalReconstruct nodes Kex τ - g τ‖ ≤
          By' / ((M + 1).factorial : ℝ) * h ^ (M + 1) := by
        rw [hKex_eq_g, norm_sub_rev]; simpa [add_sub_cancel_left] using
          Lagrange.norm_sub_nodalReconstruct_le_pow hab hnodes_inj hnodes_mem hg_cd_M hg_b_M hτI
      rw [hsplit_K]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by simp only [C_err]; ring))
    rw [he_int]
    have hst_le : |s - t₀| ≤ h := (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hslope_diff).trans
      ((mul_le_mul_of_nonneg_left hst_le (by positivity)).trans_eq (by rw [pow_succ]; ring))
  -- Step 2: Uniform derivative bounds on u_coll of all orders k ≤ d + 2
  have hu_coll_smooth : ContDiff ℝ ∞ u_coll := by
    rw [contDiff_infty_iff_deriv]; refine ⟨fun t ↦
      (ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K t).differentiableAt, ?_⟩
    rw [show deriv u_coll = Lagrange.nodalReconstruct nodes K from funext fun t ↦
      (ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K t).deriv]
    exact Lagrange.contDiff_nodalReconstruct nodes K ∞
  have hu_coll_b : ∀ k ≤ d + 2, ∀ s ∈ I, ‖iteratedDerivWithin k u_coll I s‖ ≤ C_u := by
    intro k hk s hs; cases k with
    | zero =>
      rw [iteratedDerivWithin_zero, show u_coll s = y s + e s by simp [e]]
      have hy0 := (by simpa using hy_b' 0 (Nat.zero_le _) s hs : ‖y s‖ ≤ By')
      have he1 := (he_bound s hs).trans
        (mul_le_of_le_one_right hC_err_nn (pow_le_one₀ hh_pos.le hh1))
      have hextra : 0 ≤ (M + 1 : ℝ) * By' +
          Λ_max * (By' / (M.factorial : ℝ) + L' * C_stage) := (by positivity)
      exact (norm_add_le _ _).trans (by simp only [C_u]; linarith)
    | succ m =>
      have hderiv_u : Set.EqOn (derivWithin u_coll I) (Lagrange.nodalReconstruct nodes K) I :=
        fun τ hτ ↦ (ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K
          τ).hasDerivWithinAt.derivWithin (hu τ hτ)
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_u hs]; by_cases hmM : m ≤ M
      · let TM := taylorWithinEval g M I t₀
        let V2 := fun j ↦ g (nodes j) - TM (nodes j); let V3 := K - Kex
        have hK_decomp : Lagrange.nodalReconstruct nodes K = (TM + Lagrange.nodalReconstruct nodes
          V2) + Lagrange.nodalReconstruct nodes V3 := funext fun τ ↦ by
            change _ = TM τ + Lagrange.nodalReconstruct nodes V2 τ +
              Lagrange.nodalReconstruct nodes V3 τ
            conv_rhs => rw [show TM τ = Lagrange.nodalReconstruct nodes (fun j ↦ TM (nodes j)) τ
              from (nodalReconstruct_taylorWithinEval_eq le_rfl hh_pos.ne' hξ g I τ).symm]
            simp only [Lagrange.nodalReconstruct_apply, V2, V3, Pi.sub_apply, hKex_eq_g, smul_sub,
              Finset.sum_sub_distrib]; abel
        have hTM_smooth : ContDiff ℝ ∞ TM := by
          rw [show TM = fun x ↦ ∑ r ∈ Finset.range (M + 1), ((r.factorial : ℝ)⁻¹ * (x - t₀) ^ r) •
            iteratedDerivWithin r g I t₀ from funext fun x ↦ taylor_within_apply g M I t₀ x]
          exact ContDiff.sum fun r _ ↦
            (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow r)).smul contDiff_const
        have h12_cd : ContDiff ℝ ∞ (TM + Lagrange.nodalReconstruct nodes V2) :=
          hTM_smooth.add (Lagrange.contDiff_nodalReconstruct nodes V2 ∞)
        have hadd1 := iteratedDerivWithin_add hs hu (h12_cd.contDiffWithinAt.of_le (coe_le_infty m))
          ((Lagrange.contDiff_nodalReconstruct nodes V3 ∞).contDiffWithinAt.of_le (coe_le_infty m))
        have hadd2 := iteratedDerivWithin_add hs hu (hTM_smooth.contDiffWithinAt.of_le
          (coe_le_infty m)) ((Lagrange.contDiff_nodalReconstruct nodes V2 ∞).contDiffWithinAt.of_le
            (coe_le_infty m))
        rw [show iteratedDerivWithin m (Lagrange.nodalReconstruct nodes K) I s =
            iteratedDerivWithin m TM I s + iteratedDerivWithin m (Lagrange.nodalReconstruct
              nodes V2) I s + iteratedDerivWithin m (Lagrange.nodalReconstruct nodes V3) I s by
          rw [hK_decomp]; exact hadd1.trans (congrArg (· + iteratedDerivWithin m
            (Lagrange.nodalReconstruct nodes V3) I s) hadd2)]
        have hTM_b : ‖iteratedDerivWithin m TM I s‖ ≤ (M + 1 : ℝ) * By' := by
          rw [iteratedDerivWithin_taylorWithinEval hab M hmM hs, taylor_within_apply]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ By') fun r hr ↦
            ?_).trans ?_)
          · have hiter : iteratedDerivWithin r (iteratedDerivWithin m g I) I t₀ =
              iteratedDerivWithin (r + m + 1) y I t₀ := by
              have h1 : iteratedDerivWithin m g I = (fun q ↦ derivWithin q I)^[m] g := funext fun _
                ↦ iteratedDerivWithin_eq_iterate
              rw [iteratedDerivWithin_eq_iterate, h1, ← Function.iterate_add_apply, ←
                iteratedDerivWithin_eq_iterate, ← iteratedDerivWithin_succ']
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr
              (Nat.cast_nonneg _)), abs_pow, abs_of_nonneg (by linarith [hs.1]), hiter]
            exact (mul_le_mul (mul_le_mul
              (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r))
              (pow_le_one₀ (by linarith [hs.1]) (by linarith [hs.2, hh1]))
              (pow_nonneg (by linarith [hs.1]) _) zero_le_one)
              (hy_b' (r + m + 1) (by have := Finset.mem_range.mp hr; omega) t₀
                (Set.left_mem_Icc.mpr hab.le))
              (norm_nonneg _) (by positivity)).trans_eq (by ring)
          · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : M - m + 1 ≤ M + 1)) hBy'
        have hσ : (s - t₀) / h ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hs.1]) hh_pos.le,
          (div_le_one hh_pos).mpr (by linarith [hs.2])⟩
        have hΛ_le : lagrangeDerivSup ξ m ≤ Λ_max := Finset.single_le_sum (fun i _ ↦
          lagrangeDerivSup_nonneg ξ i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM))
        have hrec_gen : ∀ (V : Fin (M + 1) → E) (BV : ℝ), 0 ≤ BV → ‖V‖ ≤ BV → ‖iteratedDerivWithin
          m (Lagrange.nodalReconstruct nodes V) I s‖ ≤ h⁻¹ ^ m * Λ_max * BV := fun V BV hBV0 hV ↦
          by
          rw [iteratedDerivWithin_nodalReconstruct_affine hh_pos ξ V m hs, norm_smul,
            Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hh_pos) m), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦
            |(Polynomial.derivative^[m] (Lagrange.basis Finset.univ ξ j)).eval ((s - t₀) / h)| *
            BV) fun j _ ↦ ?_).trans ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm V j).trans hV) (abs_nonneg _)
          · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
              ((sum_abs_iterate_derivative_basis_le ξ m hσ).trans hΛ_le) hBV0
        have hV2_norm : ‖V2‖ ≤ (By' / (M.factorial : ℝ)) * h ^ (M + 1) := (pi_norm_le_iff_of_nonneg
          (by positivity)).mpr fun j ↦
            (taylor_mean_remainder_bound hg_cd_M (hnodes_mem j) hg_b_M).trans <| by
              calc By' * (nodes j - t₀) ^ (M + 1) / (M.factorial : ℝ)
                  ≤ By' * h ^ (M + 1) / (M.factorial : ℝ) := by
                    gcongr <;> linarith [(hnodes_mem j).1, (hnodes_mem j).2]
                _ = (By' / (M.factorial : ℝ)) * h ^ (M + 1) := (by ring)
        have hpow_c : ∀ q : ℕ, m ≤ q → h⁻¹ ^ m * h ^ q ≤ 1 := fun q hmq ↦ by
          rw [show q = m + (q - m) by omega, pow_add, ← mul_assoc, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero m hh_pos.ne'), one_mul]
          exact pow_le_one₀ hh_pos.le hh1
        have hV2_b : ‖iteratedDerivWithin m (Lagrange.nodalReconstruct nodes V2) I s‖ ≤ Λ_max *
          (By' / (M.factorial : ℝ)) :=
          (hrec_gen V2 _ (by positivity) hV2_norm).trans ((le_of_eq (by ring :
            h⁻¹ ^ m * Λ_max * ((By' / (M.factorial : ℝ)) * h ^ (M + 1)) = Λ_max * (By' /
              (M.factorial : ℝ)) * (h⁻¹ ^ m * h ^ (M + 1)))).trans
            (mul_le_of_le_one_right (by positivity) (hpow_c (M + 1) (by omega))))
        have hV3_b : ‖iteratedDerivWithin m (Lagrange.nodalReconstruct nodes V3) I s‖ ≤ Λ_max * (L'
          * C_stage) :=
          (hrec_gen V3 _ (by positivity) hK_err).trans ((le_of_eq (by ring :
            h⁻¹ ^ m * Λ_max * (L' * C_stage * h ^ (M + 2)) = Λ_max * (L' * C_stage) * (h⁻¹ ^ m * h
              ^ (M + 2)))).trans
            (mul_le_of_le_one_right (by positivity) (hpow_c (M + 2) (by omega))))
        exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
          (((add_le_add (add_le_add hTM_b hV2_b) hV3_b).trans_eq (by ring :
            (M + 1 : ℝ) * By' + Λ_max * (By' / (M.factorial : ℝ)) + Λ_max * (L' * C_stage) =
              0 + ((M + 1 : ℝ) * By' + Λ_max * (By' / (M.factorial : ℝ) + L' * C_stage)))).trans
            (add_le_add_left (add_nonneg hBy' hC_err_nn) _))
      · rw [iteratedDerivWithin_nodalReconstruct_affine hh_pos ξ K m hs]
        have hzero : ∀ j : Fin (M + 1), Polynomial.derivative^[m] (Lagrange.basis Finset.univ ξ j)
          = 0 := fun j ↦ by
          have hd_b := Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
          simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd_b
          exact Polynomial.iterate_derivative_eq_zero (by omega)
        have hsum0 : (∑ j : Fin (M + 1), (Polynomial.derivative^[m] (Lagrange.basis Finset.univ ξ
          j)).eval ((s - t₀) / h) • K j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, Polynomial.eval_zero, zero_smul]
        rw [hsum0, smul_zero, norm_zero]; exact hC_u_nn
  -- Step 3: Smoothness and C^{d+1} bounds on M_lin, defect, and backward propagator R
  let projInr : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E (ℝ × E)
    E).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hprojInr_norm : ‖projInr‖ ≤ 1 := projInr.opNorm_le_bound zero_le_one fun A ↦ by
    rw [one_mul]; refine (projInr A).opNorm_le_bound (norm_nonneg A) fun v ↦ ?_
    simpa [projInr, Prod.norm_def] using A.le_opNorm (0, v)
  let M_lin : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (f s) (y s)
  have hM_lin_eq : M_lin = projInr ∘ (fderiv ℝ (Function.uncurry f)) ∘ (fun s ↦ (s, y s)) := by
    ext s v
    have hdiff_F : DifferentiableAt ℝ (Function.uncurry f) (s, y s) := (hf_smooth.differentiable
      (by positivity)).differentiableAt
    have hinr : HasFDerivAt (fun z : E ↦ (s, z)) (ContinuousLinearMap.inr ℝ ℝ E) (y s) := by
      simpa using ((ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt (x := y s)).const_add (s, (0 : E))
    have hfs : HasFDerivAt (f s) ((fderiv ℝ (Function.uncurry f) (s, y s)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) (y s) := hdiff_F.hasFDerivAt.comp (y s) hinr
    change (fderiv ℝ (f s) (y s)) v = _; rw [hfs.fderiv]; rfl
  let dF := fderiv ℝ (Function.uncurry f)
  have hdF_cd : ContDiff ℝ (d + 1) dF := hf_smooth.fderiv_right (m := (d + 1 : ℕ)) (by norm_cast)
  have hdF_b : ∀ j ≤ d + 1, ∀ p : ℝ × E, ‖iteratedFDeriv ℝ j dF p‖ ≤ Bf' := fun j hj p ↦ by
    have hnorm : ‖iteratedFDeriv ℝ j dF p‖ = ‖iteratedFDeriv ℝ (j + 1) (Function.uncurry f) p‖ :=
      by
      simpa [dF, iteratedFDerivWithin_univ, fderivWithin_univ] using
        norm_iteratedFDerivWithin_fderivWithin (𝕜 := ℝ) (f := Function.uncurry f) uniqueDiffOn_univ
        (Set.mem_univ p) (n := j)
    rw [hnorm]; exact (hf_bound (j + 1) (Nat.succ_le_succ hj) p).trans (le_max_left Bf 0)
  have hγy_cd : ContDiffOn ℝ (d + 1) (fun s ↦ (s, y s)) I :=
    contDiffOn_id.prodMk (hy_cd.of_le (by exact_mod_cast Nat.le_succ (d + 1)))
  have hM_cd : ContDiffOn ℝ (d + 1) M_lin I := by
    rw [hM_lin_eq]; exact projInr.contDiff.comp_contDiffOn (hdF_cd.comp_contDiffOn hγy_cd)
  have hM_0 : ∀ s ∈ I, ‖M_lin s‖ ≤ Bf' := fun s _ ↦ by
    rw [hM_lin_eq]; exact (projInr.le_opNorm _).trans
      ((mul_le_mul hprojInr_norm (by simpa using hdF_b 0 (Nat.zero_le _) (s, y s))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hM_b : ∀ k ≤ d + 1, ∀ s ∈ I, ‖iteratedFDerivWithin ℝ k M_lin I s‖ ≤ B_M := fun k hk s hs ↦ by
    rw [hM_lin_eq]
    have h1 := projInr.norm_iteratedFDerivWithin_comp_left ((hdF_cd.comp_contDiffOn hγy_cd) s hs)
      hu hs (by exact_mod_cast hk)
    have h2 := norm_iteratedFDerivWithin_comp_graph_le hab hk hBf' hBy' hdF_cd hdF_b
      (hy_cd.of_le (by exact_mod_cast Nat.le_succ (d + 1)))
      (fun i hi ↦ hy_b' i (hi.trans (Nat.le_succ _))) hs
    exact (h1.trans (mul_le_mul hprojInr_norm h2 (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)
  obtain ⟨hR_cd, hR_0, hR_b⟩ := contDiffOn_and_norm_propagator_le hh_pos hh1 hB_M_nn hM_cd hM_0 hM_b
  set R := TauCeti.linearPropagator (TauCeti.extendIcc t₀ (t₀ + h) hab.le M_lin) (t₀ + h)
  let defect := fun s ↦ deriv u_coll s - f s (u_coll s)
  let quadRem := fun s ↦ f s (u_coll s) - f s (y s) - M_lin s (e s)
  have hdu_smooth : ContDiff ℝ ∞ (deriv u_coll) := by
    rw [show deriv u_coll = Lagrange.nodalReconstruct nodes K from funext fun t ↦
      (ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K t).deriv]
    exact Lagrange.contDiff_nodalReconstruct nodes K ∞
  have hfu_cd : ContDiffOn ℝ (d + 1) (fun s ↦ f s (u_coll s)) I :=
    (hf_smooth.of_le (by exact_mod_cast Nat.le_succ (d + 1))).comp_contDiffOn
      (contDiffOn_id.prodMk (hu_coll_smooth.contDiffOn.of_le (coe_le_infty (d + 1))))
  have hdef_cd : ContDiffOn ℝ (d + 1) defect I :=
    (hdu_smooth.contDiffOn.of_le (coe_le_infty (d + 1))).sub hfu_cd
  have hdef_b : ∀ k ≤ d + 1, ∀ s ∈ I, ‖iteratedFDerivWithin ℝ k defect I s‖ ≤ B_def :=
    fun k hk s hs ↦ by
      have hsub := iteratedFDerivWithin_sub_apply
        (hdu_smooth.contDiffWithinAt.of_le (coe_le_infty k))
        ((hfu_cd.of_le (by exact_mod_cast hk)) s hs) hu hs
      have h1 : ‖iteratedFDerivWithin ℝ k (deriv u_coll) I s‖ ≤ C_u := by
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        have hcongr_du : Set.EqOn (deriv u_coll) (derivWithin u_coll I) I := fun τ hτ ↦ by
          rw [(ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K τ).deriv,
            (ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K
              τ).hasDerivWithinAt.derivWithin (hu τ hτ)]
        rw [iteratedDerivWithin_congr hcongr_du hs, ← iteratedDerivWithin_succ']
        exact hu_coll_b (k + 1) (Nat.succ_le_succ hk) s hs
      have h2 : ‖iteratedFDerivWithin ℝ k (fun t ↦ f t (u_coll t)) I s‖ ≤
          ((d + 1).factorial : ℝ) * Bf' * D_u ^ (d + 1) :=
        norm_iteratedFDerivWithin_comp_graph_le hab hk hBf' hC_u_nn
          (hf_smooth.of_le (by exact_mod_cast Nat.le_succ (d + 1)))
          (fun i hi p ↦ (hf_bound i (hi.trans (Nat.le_succ _)) p).trans (le_max_left Bf 0))
          (hu_coll_smooth.contDiffOn.of_le (coe_le_infty (d + 1)))
          (fun i hi ↦ hu_coll_b i (hi.trans (Nat.le_succ _))) hs
      rw [show defect = deriv u_coll - fun t ↦ f t (u_coll t) from rfl, hsub]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  -- Step 4: Exact variation-of-constants identity for e(t₀ + h)
  have hM_ext_cont : Continuous (TauCeti.extendIcc t₀ (t₀ + h) hab.le M_lin) :=
    TauCeti.continuous_extendIcc_of_continuousOn hab.le hM_cd.continuousOn
  have hRe_deriv : ∀ s ∈ Set.uIcc t₀ (t₀ + h), HasDerivAt (fun σ ↦ R σ (e σ))
      (R s (defect s) + R s (quadRem s)) s := by
    rw [Set.uIcc_of_le hab.le]; intro s hs
    have hR_d : HasDerivAt R (-(R s * M_lin s)) s :=
      TauCeti.hasDerivAt_linearPropagator_extendIcc_right hab.le hM_cd.continuousOn (t₀ + h) hs
    have hu_d : HasDerivAt u_coll (deriv u_coll s) s := by
      have hd := ButcherTableau.hasDerivAt_collocationPoly t₀ h ξ (y t₀) K s; rwa [hd.deriv]
    have he_d : HasDerivAt e (defect s + quadRem s + M_lin s (e s)) s :=
      (hu_d.sub (hode s hs)).congr_deriv (by simp only [defect, quadRem]; abel)
    refine (hR_d.clm_apply he_d).congr_deriv ?_
    change -(R s (M_lin s (e s))) + R s (defect s + quadRem s + M_lin s (e s)) = _
    rw [map_add, map_add]; abel
  have hRdef_cd : ContDiffOn ℝ (d + 1) (fun s ↦ R s (defect s)) I := hR_cd.clm_apply hdef_cd
  have hquad_cont : ContinuousOn quadRem I := (hfu_cd.continuousOn.sub
    (hf_smooth.continuous.comp_continuousOn hγy_cd.continuousOn)).sub
    (hM_cd.continuousOn.clm_apply (hu_coll_smooth.continuous.continuousOn.sub hy_cd.continuousOn))
  have hRdef_int : IntervalIntegrable (fun s ↦ R s (defect s)) volume t₀ (t₀ + h) :=
    hRdef_cd.continuousOn.intervalIntegrable_of_Icc hab.le
  have hRquad_int : IntervalIntegrable (fun s ↦ R s (quadRem s)) volume t₀ (t₀ + h) :=
    (hR_cd.continuousOn.clm_apply hquad_cont).intervalIntegrable_of_Icc hab.le
  have hftc_Re := intervalIntegral.integral_eq_sub_of_hasDerivAt hRe_deriv
    (hRdef_int.add hRquad_int)
  rw [intervalIntegral.integral_add hRdef_int hRquad_int] at hftc_Re
  have hout_eq : (ButcherTableau.collocation ξ).stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h) =
      (∫ s in t₀..(t₀ + h), R s (defect s)) + ∫ s in t₀..(t₀ + h), R s (quadRem s) := by
    rw [← ButcherTableau.collocationPoly_right_eq_stageOutNonauto hh_pos.ne']; change e (t₀ + h) = _
    have he0 : e t₀ = 0 := sub_eq_zero.mpr (ButcherTableau.collocationPoly_left t₀ h ξ (y t₀) K)
    have hR1 : R (t₀ + h) = 1 := TauCeti.linearPropagator_self hM_ext_cont (t₀ + h)
    have hlhs : R (t₀ + h) (e (t₀ + h)) - R t₀ (e t₀) = e (t₀ + h) := by
      rw [hR1, he0, map_zero, sub_zero]; rfl
    rw [← hlhs, hftc_Re]
  -- Step 5: Quadrature superconvergence on R s (defect s) + quadratic remainder bound
  have hdef_nodes : ∀ j : Fin (M + 1), defect (t₀ + h * ξ j) = 0 := fun j ↦ by
    obtain ⟨_, hderiv_j⟩ :=
      (ButcherTableau.isStageSolutionNonauto_collocation_iff hh_pos.ne' hξ).mp hY j
    have hd_u : HasDerivAt u_coll (f (t₀ + h * ξ j) (u_coll (t₀ + h * ξ j))) (t₀ + h * ξ j) :=
      hderiv_j
    change deriv u_coll _ - _ = 0; rw [hd_u.deriv, sub_self]
  let Q := Quadrature.interpolatoryUnitRule ξ
  have hQ_zero : Q.evalInterval t₀ h (fun s ↦ R s (defect s)) = 0 := by
    rw [Quadrature.UnitRule.evalInterval_apply, Finset.sum_eq_zero fun j _ ↦ by
      rw [Quadrature.interpolatoryUnitRule_nodes, hdef_nodes j, map_zero, smul_zero], smul_zero]
  have hRdef_b : ∀ s ∈ I, ‖iteratedDerivWithin (d + 1) (fun σ ↦ R σ (defect σ)) I s‖ ≤ B_prod :=
    fun s hs ↦ by
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      refine (norm_iteratedFDerivWithin_clm_apply hR_cd hdef_cd hu hs le_rfl).trans
        (Finset.sum_le_sum fun i hi ↦ mul_le_mul (mul_le_mul_of_nonneg_left
          (hR_b i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s hs) (Nat.cast_nonneg _))
          (hdef_b (d + 1 - i) (Nat.sub_le _ _) s hs) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (propagatorDerivBound_nonneg hB_M_nn i)))
  have hI1 : ‖∫ s in t₀..(t₀ + h), R s (defect s)‖ ≤
      (1 + Q.weightNorm) * B_prod / ((d + 1).factorial : ℝ) * h ^ (d + 2) := by
    have hq := Q.norm_integral_sub_evalInterval_le_of_contDiff
      ((Quadrature.UnitRule.isInUnitInterval_iff Q).mpr hξ_mem) hQ hh_pos hRdef_cd hRdef_b
    rwa [hQ_zero, sub_zero] at hq
  have hI2 : ‖∫ s in t₀..(t₀ + h), R s (quadRem s)‖ ≤
      Real.exp Bf' * (2 * Bf' * C_err ^ 2) * h ^ (d + 2) := by
    have hpt : ∀ s ∈ Set.uIoc t₀ (t₀ + h),
        ‖R s (quadRem s)‖ ≤ Real.exp Bf' * (2 * Bf' * C_err ^ 2) * h ^ (2 * M + 4) := by
      rw [Set.uIoc_of_le hab.le]; intro s hs; have hsI : s ∈ I := Set.Ioc_subset_Icc_self hs
      have hf2 : ContDiff ℝ 2 (Function.uncurry f) :=
        hf_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ d + 2))
      have hq_le := (norm_quadRem_le hf2
        (fun k hk p ↦ (hf_bound k (hk.trans (by omega)) p).trans (le_max_left Bf 0))
        s (y s) (u_coll s)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (he_bound s hsI) 2) (by positivity))
      exact ((R s).le_opNorm _).trans
        ((mul_le_mul (hR_0 s hsI) hq_le (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [add_sub_cancel_left, abs_of_pos hh_pos] at hint
    have hpow_eq : Real.exp Bf' * (2 * Bf' * C_err ^ 2) * h ^ (2 * M + 4) * h =
        Real.exp Bf' * (2 * Bf' * C_err ^ 2) * h ^ (2 * M + 5) := by
      rw [show 2 * M + 5 = (2 * M + 4) + 1 by omega, pow_succ]; ring
    exact hint.trans (hpow_eq ▸ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh_pos.le hh1 (by omega)) (by positivity))
  rw [hout_eq]
  exact (norm_add_le _ _).trans ((add_le_add hI1 hI2).trans_eq (by simp only [C_total, Q]; ring))
end Complete
end CollocationSuperconvergence
/-! ### 4. Right Gauss–Radau, Gauss–Lobatto, and Uniform Collocation Specializations -/
/-- The `(p + 1)`-stage right Gauss–Radau (Radau IIA) collocation Butcher tableau on `(0, 1]`. -/
def radauCollocationTableau (p : ℕ) : ButcherTableau (p + 1) := ButcherTableau.collocation
    (radauUnitNode p)
theorem radauCollocationTableau_def (p : ℕ) : radauCollocationTableau p =
    ButcherTableau.collocation (radauUnitNode p) := rfl
@[simp, grind =] theorem radauCollocationTableau_nodes_apply (p : ℕ) (m : Fin (p + 1)) :
    (radauCollocationTableau p).nodes m = radauUnitNode p m := rfl
theorem radauCollocationTableau_weights_eq (p : ℕ) (j : Fin (p + 1)) : (radauCollocationTableau
    p).weights j = radauRefWeight p j / 2 := by
  rw [radauCollocationTableau_def, ButcherTableau.collocation_weights_eq_interpolatoryUnitRule,
    interpolatoryUnitRule_radauUnitNode_weights]
theorem two_mul_radauCollocationTableau_matrix (p : ℕ) (m j : Fin (p + 1)) : 2 *
    (radauCollocationTableau p).matrix m j = ∫ s in (-1 : ℝ)..radauRefNode p m, (radauLagrange p
    j).eval s := by
  rw [radauCollocationTableau_def, ButcherTableau.collocation_matrix_apply,
    integral_basis_radauUnitNode, ← radauRefNode_eq_affine_radauUnitNode]; ring
theorem two_mul_radauCollocationTableau_matrix_eq_neg_sdgMatrixL_inv (p : ℕ) (m j : Fin (p + 1)) :
    2 * (radauCollocationTableau p).matrix m j = -((sdgMatrixL p)⁻¹ m j) * radauRefWeight p j := by
  rw [two_mul_radauCollocationTableau_matrix, ← neg_sdgMatrixL_inv_mul_radauRefWeight]
theorem radauCollocationTableau_matrix_last (p : ℕ) (j : Fin (p + 1)) : (radauCollocationTableau
    p).matrix (Fin.last p) j = (radauCollocationTableau p).weights j :=
    ButcherTableau.collocation_matrix_eq_weights_of_node_one (radauUnitNode_last p) j
/-- **Stiff accuracy readout identity for right Gauss–Radau collocation**. -/
theorem radauCollocationTableau_stageOutNonauto_eq_last {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {p : ℕ} {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin (p + 1) → E} (hY :
    (radauCollocationTableau p).IsStageSolutionNonauto f t₀ h y₀ Y) : (radauCollocationTableau
    p).stageOutNonauto f t₀ h y₀ Y = Y (Fin.last p) := by
  rw [← ButcherTableau.isStageSolutionNonauto_iff_forall.mp hY (Fin.last p),
    ButcherTableau.stageOutNonauto_apply]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [radauCollocationTableau_matrix_last]
/-- **Equivalence between right Gauss–Radau collocation stages and the incremental $\tilde{L}$ DG
fixed-point system**. -/
theorem radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave {E : Type*} [AddCommGroup
    E] [Module ℝ E] {p : ℕ} {f : ℝ → E → E} {t_n dt : ℝ} {u_n : E} {Y : Fin (p + 1) → E} :
    (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt u_n Y ↔ Y 0 = u_n + (dt / 2) • ∑ j
    : Fin (p + 1), (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (Y j) ∧ ∀
    m : Fin p, Y m.succ = Y m.castSucc + (dt / 2) • ∑ j : Fin (p + 1), (sdgMatrixLWave p m.succ j *
    radauRefWeight p j) • f (radauNode t_n dt p j) (Y j) := by
  have hrow_eq : ∀ i : Fin (p + 1), u_n + dt • ∑ j : Fin (p + 1), (radauCollocationTableau
    p).matrix i j • f (t_n + dt * radauUnitNode p j) (Y j) = u_n + (dt / 2) • ∑ j : Fin (p + 1),
    (-((sdgMatrixL p)⁻¹ i j) * radauRefWeight p j) • f (radauNode t_n dt p j) (Y j) := fun i ↦ by
      congr 1; rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, smul_smul, ← two_mul_radauCollocationTableau_matrix_eq_neg_sdgMatrixL_inv]
      congr 1; ring
  have h0_sum : (∑ j : Fin (p + 1), (-((sdgMatrixL p)⁻¹ 0 j) * radauRefWeight p j) • f (radauNode
    t_n dt p j) (Y j)) = ∑ j : Fin (p + 1), (sdgMatrixLWave p 0 j * radauRefWeight p j) • f
    (radauNode t_n dt p j) (Y j) := Finset.sum_congr rfl fun j _ ↦ by
      rw [sdgMatrixLWave_zero_mul_radauRefWeight, neg_sdgMatrixL_inv_mul_radauRefWeight]
  rw [ButcherTableau.isStageSolutionNonauto_iff_forall]
  simp_rw [radauCollocationTableau_nodes_apply, hrow_eq]
  constructor
  · intro hY; refine ⟨(hY 0).symm.trans (by rw [h0_sum]), fun m ↦ eq_add_of_sub_eq' ?_⟩
    rw [(hY m.succ).symm, (hY m.castSucc).symm, add_sub_add_left_eq_sub, ← smul_sub, ←
      Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, sdgMatrixLWave_succ_mul_radauRefWeight, neg_sdgMatrixL_inv_mul_radauRefWeight,
      neg_sdgMatrixL_inv_mul_radauRefWeight, intervalIntegral.integral_interval_sub_left
      ((radauLagrange p j).continuous.intervalIntegrable _ _) ((radauLagrange p
      j).continuous.intervalIntegrable _ _)]
  · rintro ⟨h0, hsucc⟩ i; refine Fin.induction ?_ (fun m ih ↦ ?_) i
    · rw [h0, h0_sum]
    · rw [hsucc m, ← ih, add_assoc, ← smul_add, ← Finset.sum_add_distrib]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, sdgMatrixLWave_succ_mul_radauRefWeight,
        neg_sdgMatrixL_inv_mul_radauRefWeight, neg_sdgMatrixL_inv_mul_radauRefWeight,
        intervalIntegral.integral_add_adjacent_intervals ((radauLagrange p
        j).continuous.intervalIntegrable _ _) ((radauLagrange p j).continuous.intervalIntegrable _
        _)]
/-- **Local $O(h^{2p+2})$ superconvergence of `(p + 1)`-stage right Gauss–Radau collocation**
(readout form) in any real Banach space `E`. -/
theorem norm_radauCollocation_stageOut_superconvergence_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) {f : ℝ → E → E} (hf_smooth : ContDiff ℝ (2 * p + 2)
    (Function.uncurry f)) {L Bf By : ℝ} (hf_lip : ∀ (t : ℝ) (u v : E), ‖f t u - f t v‖ ≤ L * ‖u -
    v‖) (hf_bound : ∀ k ≤ 2 * p + 2, ∀ q : ℝ × E, ‖iteratedFDeriv ℝ k (Function.uncurry f) q‖ ≤ Bf)
    : ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin (p + 1) → E), h ∈ Set.Ioc 0 h₀ → (∀ t ∈
    Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t) → (∀ k ≤ 2 * p + 2, ∀ t ∈ Set.Icc t₀ (t₀ + h),
    ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t‖ ≤ By) → (radauCollocationTableau
    p).IsStageSolutionNonauto f t₀ h (y t₀) Y → ‖(radauCollocationTableau p).stageOutNonauto f t₀ h
    (y t₀) Y - y (t₀ + h)‖ ≤ C * h ^ (2 * p + 2) := norm_collocation_stageOut_superconvergence_le
    (M := p) (d := 2 * p) (by omega) (Nat.le_add_right _ 2) (injective_radauUnitNode p)
    (radauUnitNode_mem_Icc p) (isExactOfDegree_radauUnitNode p) hf_smooth hf_lip hf_bound
/-- **Local $O(h^{2p+2})$ superconvergence of the final right Gauss–Radau stage `Y (Fin.last p)`**
in any real Banach space `E`. -/
theorem norm_radauCollocation_last_superconvergence_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) {f : ℝ → E → E} (hf_smooth : ContDiff ℝ (2 * p + 2)
    (Function.uncurry f)) {L Bf By : ℝ} (hf_lip : ∀ (t : ℝ) (u v : E), ‖f t u - f t v‖ ≤ L * ‖u -
    v‖) (hf_bound : ∀ k ≤ 2 * p + 2, ∀ q : ℝ × E, ‖iteratedFDeriv ℝ k (Function.uncurry f) q‖ ≤ Bf)
    : ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin (p + 1) → E), h ∈ Set.Ioc 0 h₀ → (∀ t ∈
    Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t) → (∀ k ≤ 2 * p + 2, ∀ t ∈ Set.Icc t₀ (t₀ + h),
    ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t‖ ≤ By) → (radauCollocationTableau
    p).IsStageSolutionNonauto f t₀ h (y t₀) Y → ‖Y (Fin.last p) - y (t₀ + h)‖ ≤ C * h ^ (2 * p + 2)
    := by
  obtain ⟨h₀, hh₀, C, hC, hbound⟩ := norm_radauCollocation_stageOut_superconvergence_le p hf_smooth
    hf_lip hf_bound
  refine ⟨h₀, hh₀, C, hC, fun t₀ h y Y hh hode hy_b hY ↦ ?_⟩
  rw [← radauCollocationTableau_stageOutNonauto_eq_last hY]; exact hbound t₀ h y Y hh hode hy_b hY
/-- The `(p + 1)`-stage Gauss–Lobatto–Legendre collocation Butcher tableau on `[0, 1]`. -/
def lobattoCollocationTableau (p : ℕ) : ButcherTableau (p + 1) := ButcherTableau.collocation
    (Quadrature.gaussLobattoUnitNodes p)
theorem lobattoCollocationTableau_def (p : ℕ) : lobattoCollocationTableau p =
    ButcherTableau.collocation (Quadrature.gaussLobattoUnitNodes p) := rfl
theorem lobattoCollocationTableau_stageOutNonauto_eq_last {E : Type*} [AddCommMonoid E] [Module ℝ
    E] {p : ℕ} (hp : 1 ≤ p) {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin (p + 1) → E} (hY :
    (lobattoCollocationTableau p).IsStageSolutionNonauto f t₀ h y₀ Y) : (lobattoCollocationTableau
    p).stageOutNonauto f t₀ h y₀ Y = Y (Fin.last p) := by
  rw [← ButcherTableau.isStageSolutionNonauto_iff_forall.mp hY (Fin.last p),
    ButcherTableau.stageOutNonauto_apply]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lobattoCollocationTableau_def, ButcherTableau.collocation_matrix_eq_weights_of_node_one
    (Quadrature.gaussLobattoUnitNodes_last hp) j]
/-- **Local $O(h^{2p+1})$ superconvergence of `(p + 1)`-stage Gauss–Lobatto collocation (`1 ≤ p`)**
in any real Banach space `E`, corresponding to reduced global accuracy order `2 * p`. -/
theorem norm_lobattoCollocation_stageOut_superconvergence_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℕ} (hp : 1 ≤ p) {f : ℝ → E → E} (hf_smooth : ContDiff
    ℝ (2 * p + 1) (Function.uncurry f)) {L Bf By : ℝ} (hf_lip : ∀ (t : ℝ) (u v : E), ‖f t u - f t
    v‖ ≤ L * ‖u - v‖) (hf_bound : ∀ k ≤ 2 * p + 1, ∀ q : ℝ × E, ‖iteratedFDeriv ℝ k
    (Function.uncurry f) q‖ ≤ Bf) : ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin (p + 1) →
    E), h ∈ Set.Ioc 0 h₀ → (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t) → (∀ k ≤ 2 * p +
    1, ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t‖ ≤ By) →
    (lobattoCollocationTableau p).IsStageSolutionNonauto f t₀ h (y t₀) Y →
    ‖(lobattoCollocationTableau p).stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * h ^ (2 * p +
    1) := by
  have hd_add : (2 * p - 1) + 2 = 2 * p + 1 := (by omega)
  have hd_cast : ((2 * p - 1 : ℕ) : ℕ∞ω) + 2 = 2 * (p : ℕ∞ω) + 1 := by
    have : ((2 * p - 1 + 2 : ℕ) : ℕ∞ω) = ((2 * p + 1 : ℕ) : ℕ∞ω) := congrArg Nat.cast hd_add
    simpa [Nat.cast_add, Nat.cast_mul] using this
  simpa only [lobattoCollocationTableau_def, hd_add] using
    norm_collocation_stageOut_superconvergence_le (M := p) (d := 2 * p - 1) (by omega) (by omega)
    (Quadrature.injective_gaussLobattoUnitNodes p) (Quadrature.gaussLobattoUnitNodes_mem_Icc p)
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule hp) (by rwa [hd_cast]) hf_lip
    (by rwa [hd_add])
/-- The `(p + 1)`-stage uniform (equidistant) collocation Butcher tableau on `[0, 1]`. -/
def uniformCollocationTableau (p : ℕ) : ButcherTableau (p + 1) := ButcherTableau.collocation
    (Quadrature.equidistantUnitNodes p)
theorem uniformCollocationTableau_def (p : ℕ) : uniformCollocationTableau p =
    ButcherTableau.collocation (Quadrature.equidistantUnitNodes p) := rfl
/-- **Local $O(h^{p+2})$ accuracy of `(p + 1)`-stage uniform collocation** in any real Banach space
`E`, corresponding to global accuracy order `p + 1` on equidistant nodes. -/
theorem norm_uniformCollocation_stageOut_superconvergence_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) {f : ℝ → E → E}
    (hf_smooth : ContDiff ℝ (p + 2) (Function.uncurry f)) {L Bf By : ℝ}
    (hf_lip : ∀ (t : ℝ) (u v : E), ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hf_bound : ∀ k ≤ p + 2, ∀ q : ℝ × E, ‖iteratedFDeriv ℝ k (Function.uncurry f) q‖ ≤ Bf) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin (p + 1) → E), h ∈ Set.Ioc 0 h₀ →
      (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t) →
      (∀ k ≤ p + 2, ∀ t ∈ Set.Icc t₀ (t₀ + h),
        ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t‖ ≤ By) →
      (uniformCollocationTableau p).IsStageSolutionNonauto f t₀ h (y t₀) Y →
      ‖(uniformCollocationTableau p).stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤
        C * h ^ (p + 2) :=
  norm_collocation_stageOut_superconvergence_le (M := p) (d := p) le_rfl (by omega)
    (Quadrature.injective_equidistantUnitNodes p) (Quadrature.equidistantUnitNodes_mem_Icc p)
    (Quadrature.isExactOfDegree_interpolatoryUnitRule
      (Quadrature.injective_equidistantUnitNodes p)) hf_smooth hf_lip hf_bound
/-! ### 5. Concrete Low-Order Witnesses and Nonlinear ODE Non-Vacuity -/
theorem radauUnitNode_one : radauUnitNode 1 0 = 1 / 3 ∧ radauUnitNode 1 1 = 1 := by
  refine ⟨?_, radauUnitNode_last 1⟩
  rw [radauUnitNode_apply, radauRefNode_apply, Quadrature.flgrNode_two.1]; norm_num
theorem sdgMatrices_zero : sdgMatrixL 0 0 0 = -1 ∧ sdgMatrixLDelta 0 0 0 = -1 ∧ sdgMatrixLWave 0 0
    0 = 1 := by
  have hlag : radauLagrange 0 0 = 1 := (by rw [radauLagrange_def, Lagrange.basis]; simp)
  have hLW : sdgMatrixLWave 0 0 0 = 1 := by
    have hmul := sdgMatrixLWave_zero_mul_radauRefWeight 0 0
    rw [show radauRefWeight 0 0 = 2 from Quadrature.flgrWeight_one_zero, radauRefNode_apply,
      Quadrature.flgrNode_one_zero, hlag] at hmul
    simp only [Polynomial.eval_one, intervalIntegral.integral_const, smul_eq_mul] at hmul; linarith
  exact ⟨by rw [sdgMatrixL_apply, hlag]; simp, by simp [sdgMatrixLDelta_apply], hLW⟩
private lemma norm_iteratedDeriv_sin_cos_le_one : ∀ k : ℕ, (∀ x : ℝ, ‖iteratedDeriv k Real.sin x‖ ≤
    1) ∧ (∀ x : ℝ, ‖iteratedDeriv k Real.cos x‖ ≤ 1)
  | 0 => ⟨fun x ↦ by simpa using Real.abs_sin_le_one x,
          fun x ↦ by simpa using Real.abs_cos_le_one x⟩
  | k + 1 => by
      obtain ⟨hsin, hcos⟩ := norm_iteratedDeriv_sin_cos_le_one k; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [iteratedDeriv_succ', Real.deriv_sin]; exact hcos x
      · rw [iteratedDeriv_succ', show deriv Real.cos = -Real.sin from funext fun _ ↦
          Real.deriv_cos, iteratedDeriv_neg, norm_neg]; exact hsin x
private lemma norm_iteratedFDeriv_clm_le_one (A : ℝ × ℝ →L[ℝ] ℝ) (hA : ‖A‖ ≤ 1) {i : ℕ} (hi : 1 ≤
    i) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ i A q‖ ≤ 1 ^ i := by
  rw [one_pow]; rcases eq_or_lt_of_le hi with rfl | hi2
  · rw [norm_iteratedFDeriv_one, A.fderiv]; exact hA
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have h0 : ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ A) q‖ = ‖iteratedFDeriv ℝ (m + 2) A q‖ := by
      simpa [iteratedFDerivWithin_univ, fderivWithin_univ] using
        norm_iteratedFDerivWithin_fderivWithin (𝕜 := ℝ) (f := A) uniqueDiffOn_univ (Set.mem_univ q)
        (n := m + 1)
    rw [← h0, show fderiv ℝ A = fun _ ↦ A from funext fun _ ↦ A.fderiv,
      iteratedFDeriv_succ_const]; simp
/-- **Joint non-vacuity witness for right Gauss–Radau collocation superconvergence** on the genuine
nonlinear, non-autonomous ODE `u' = sin u - sin (sin t) + cos t` with exact trajectory `y = sin`. -/
theorem exists_nonlinear_witness_radauCollocation_superconvergence (p : ℕ) :
    let f : ℝ → ℝ → ℝ := fun t u ↦ Real.sin u - Real.sin (Real.sin t) + Real.cos t
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ : ℝ) (h : ℝ), h ∈ Set.Ioc 0 h₀ → (∃! Y : Fin (p + 1) → ℝ,
      (radauCollocationTableau p).IsStageSolutionNonauto f t₀ h (Real.sin t₀) Y) ∧ ∀ Y : Fin (p +
      1) → ℝ, (radauCollocationTableau p).IsStageSolutionNonauto f t₀ h (Real.sin t₀) Y → ‖Y
      (Fin.last p) - Real.sin (t₀ + h)‖ ≤ C * h ^ (2 * p + 2) := by
  intro f; let N := 2 * p + 2
  have hsin_fd : ∀ k x, ‖iteratedFDeriv ℝ k Real.sin x‖ ≤ 1 := fun k x ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact (norm_iteratedDeriv_sin_cos_le_one k).1 x
  have hcos_fd : ∀ k x, ‖iteratedFDeriv ℝ k Real.cos x‖ ≤ 1 := fun k x ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact (norm_iteratedDeriv_sin_cos_le_one k).2 x
  have hf_smooth : ContDiff ℝ N (Function.uncurry f) := ((Real.contDiff_sin.comp contDiff_snd).sub
    (Real.contDiff_sin.comp (Real.contDiff_sin.comp contDiff_fst))).add
    (Real.contDiff_cos.comp contDiff_fst)
  have hf_lip : ∀ t u v : ℝ, ‖f t u - f t v‖ ≤ 1 * ‖u - v‖ := fun t u v ↦ by
    rw [show f t u - f t v = Real.sin u - Real.sin v by simp only [f]; ring, one_mul]
    simpa [Real.norm_eq_abs] using Real.abs_sin_sub_sin_le u v
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_n : ‖fstL‖ ≤ 1 := fstL.opNorm_le_bound zero_le_one fun x ↦ by simp [fstL, Prod.norm_def]
  have hsnd_n : ‖sndL‖ ≤ 1 := sndL.opNorm_le_bound zero_le_one fun x ↦ by simp [sndL, Prod.norm_def]
  let Bf : ℝ := 2 * (N.factorial : ℝ) + (N.factorial : ℝ) * (N.factorial : ℝ) ^ N
  have hf_bound : ∀ k ≤ N, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Function.uncurry f) q‖ ≤ Bf := by
    intro k hk q; let g1 := Real.sin ∘ sndL; let g2 := Real.sin ∘ (Real.sin ∘ fstL)
    let g3 := Real.cos ∘ fstL; have hg1_cd : ContDiff ℝ k g1 := Real.contDiff_sin.comp sndL.contDiff
    have hsin_fst_cd : ContDiff ℝ k (Real.sin ∘ fstL) := Real.contDiff_sin.comp fstL.contDiff
    have hg2_cd : ContDiff ℝ k g2 := Real.contDiff_sin.comp hsin_fst_cd
    have hg3_cd : ContDiff ℝ k g3 := Real.contDiff_cos.comp fstL.contDiff
    have hcomp_clm : ∀ {m : ℕ} {φ : ℝ → ℝ} {A : ℝ × ℝ →L[ℝ] ℝ}, m ≤ N → ContDiff ℝ m φ → (∀ i x,
      ‖iteratedFDeriv ℝ i φ x‖ ≤ 1) → ‖A‖ ≤ 1 → ‖iteratedFDeriv ℝ m (φ ∘ A) q‖ ≤ (N.factorial : ℝ)
      := fun {m φ A} hmN hφ hφb hA ↦ by
      have hc := norm_iteratedFDeriv_comp_le (N := m) hφ A.contDiff le_rfl q (fun i _ ↦ hφb i _)
        (fun i hi _ ↦ norm_iteratedFDeriv_clm_le_one A hA hi q)
      rw [one_pow, mul_one, mul_one] at hc; exact hc.trans (Nat.cast_le.mpr (Nat.factorial_le hmN))
    have hb1 := hcomp_clm hk Real.contDiff_sin hsin_fd hsnd_n
    have hb3 := hcomp_clm hk Real.contDiff_cos hcos_fd hfst_n
    have hb2 : ‖iteratedFDeriv ℝ k g2 q‖ ≤ (N.factorial : ℝ) * (N.factorial : ℝ) ^ N := by
      have hN1 : (1 : ℝ) ≤ (N.factorial : ℝ) := (by exact_mod_cast Nat.factorial_pos N)
      have hc2 := norm_iteratedFDeriv_comp_le (N := k) Real.contDiff_sin hsin_fst_cd le_rfl q
        (fun i _ ↦ hsin_fd i _) fun i hi1 hik ↦ (hcomp_clm (hik.trans hk) Real.contDiff_sin
          hsin_fd hfst_n).trans (le_self_pow₀ hN1 (by omega))
      have hk_fac : (k.factorial : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hk)
      have hpow : (N.factorial : ℝ) ^ k ≤ (N.factorial : ℝ) ^ N := pow_le_pow_right₀ hN1 hk
      exact hc2.trans ((by gcongr : (k.factorial : ℝ) * 1 * (N.factorial : ℝ) ^ k ≤
        (N.factorial : ℝ) * 1 * (N.factorial : ℝ) ^ N).trans_eq (by ring))
    have hg12_cd : ContDiff ℝ k (g1 - g2) := hg1_cd.sub hg2_cd
    have hfun_eq : Function.uncurry f = (g1 - g2) + g3 := rfl
    have hadd_fd := iteratedFDeriv_add_apply (hg12_cd.contDiffAt (x := q))
      (hg3_cd.contDiffAt (x := q)) (i := k)
    have hsub_fd := iteratedFDeriv_sub_apply (hg1_cd.contDiffAt (x := q))
      (hg2_cd.contDiffAt (x := q)) (i := k)
    rw [hfun_eq, hadd_fd, hsub_fd]
    have hbf : (N.factorial : ℝ) + (N.factorial : ℝ) * (N.factorial : ℝ) ^ N + (N.factorial : ℝ) =
        Bf := by dsimp only [Bf]; ring
    exact ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans
      ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq hbf)
  obtain ⟨h₁, hh₁, C, hC, hsuper⟩ := norm_radauCollocation_last_superconvergence_le p hf_smooth
    hf_lip hf_bound (By := 1)
  let T := radauCollocationTableau p; let h₂ : ℝ := 1 / (2 * (T.rowSumNorm * 1 + 1))
  have hh₂ : 0 < h₂ := by have := T.rowSumNorm_nonneg; positivity
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, C, hC, fun t₀ h hh ↦ ?_⟩
  have hstep : |h| * T.rowSumNorm * 1 ≤ 1 / 2 := (abs_of_pos hh.1).symm ▸
    collocation_step_half T hh.1 zero_le_one (hh.2.trans (min_le_right _ _))
  exact ⟨T.existsUnique_isStageSolutionNonauto (θ := 1 / 2) (fun _ u v ↦ hf_lip _ u v) zero_le_one
      ⟨by norm_num, by norm_num⟩ hstep (Real.sin t₀),
    fun Y hY ↦ hsuper t₀ h Real.sin Y ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ (fun t _ ↦
      (Real.hasDerivAt_sin t).congr_deriv (by simp [f])) (fun k _ t ht ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith [hh.1]))
          (Real.contDiff_sin (n := k)).contDiffAt ht]
        exact (norm_iteratedDeriv_sin_cos_le_one k).1 t) hY⟩
end Papers.arxiv_2312_09592
