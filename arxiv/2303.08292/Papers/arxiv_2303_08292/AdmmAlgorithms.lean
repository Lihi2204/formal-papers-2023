module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Breckling, Malena I. Español, Victoria
   Uribe, Chrisitan Bobmara, Jordan Pillow, Brandon Baldonado, "Box-Constrained $L_1/L_2$
   Minimization in Single-View Tomographic Reconstruction", arXiv:2303.08292,
   https://arxiv.org/abs/2303.08292v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Papers.arxiv_2303_08292.DiscreteOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ADMM Algorithms for Box-Constrained $L_1/L_2$ and TV Tomographic Reconstruction

Formalizes Section 2.2 and Section 3 of Breckling et
al. (`arXiv:2303.08292`, 2023-03-14):
1. **Inner ADMM linear system ($M$ and $M_{TV}$)**: `l1L2InnerOp`, coercivity, bijectivity,
   inverse linear equivalence `l1L2InnerEquiv`, and global optimality of the $u$-subproblem
   (`isMinOn_l1L2InnerQuad_iff_eq_symm`).
2. **Algorithm 1 inner and outer updates**: `l1L2InnerStep`, subproblem
   optimality for $\mathbf{d}_{j+1}$ and $v_{j+1}$, Cardano cubic scaling `alg1ParamD`,
   `alg1ParamC`, `alg1ScaleTau`, cubic root identity `alg1ScaleTau_cubic`, radial and vector
   global optimality of $\mathbf{h}^{(k+1)}$ (`isMinOn_hSubproblem_of_alg1UpdateH`), and the
   dual gradient identity `rho2_smul_b2_eq_neg_div_norm_cubed`.
3. **Algorithm 2 box-constrained TV minimization ADMM**: `tvInnerOp`,
   `tvInnerEquiv`, `tvAdmmStep`, and fixed-point global optimality on `boxSet α β`
   (`isMinOn_tvObj_of_tvAdmmStep_eq_self`).

## Main declarations

- `l1L2InnerOp`, `inner_l1L2InnerOp_eq`, `ker_l1L2InnerOp_eq_bot`, `l1L2InnerEquiv`,
  `l1L2InnerQuad`, `isMinOn_l1L2InnerQuad_iff_eq_symm`: symmetric positive-definite inner ADMM
  operator $M = \lambda A^* A - (\rho_1 + \rho_2)\triangle + \rho_3 I$ and $u$-subproblem
  optimality.
- `l1L2InnerStep`, `isMinOn_d_subproblem_l1L2InnerStep`, `isMinOn_v_subproblem_l1L2InnerStep`:
  Algorithm 1 inner ADMM iteration and exact optimality of $\mathbf{d}_{j+1}$ and $v_{j+1}$.
- `alg1ParamD`, `alg1ParamC`, `alg1ScaleTau`, `alg1ScaleTau_cubic`, `alg1ScaleTau_optimality`,
  `IsAlg1HUpdate`, `isMinOn_hSubproblem_of_isAlg1HUpdate`, `rho2_smul_b2_eq_of_isAlg1HUpdate`:
  Algorithm 1 outer $\mathbf{h}$-update cubic formula, global optimality on $\{h \ne 0\}$, and
  dual optimality relation.
- `tvInnerOp`, `tvInnerEquiv`, `tvAdmmStep`, `isMinOn_tvObj_of_tvAdmmStep_eq_self`,
  `zero_mem_limitingSubdiff_constrainedTVObj_of_tvAdmmStep_eq_self`: Algorithm 2 iteration and
  fixed-point global optimality.

## Source correspondence

From `ex_article.tex`:
- Section 2.2, `\label{alg:box}` (lines 159–193): `l1L2InnerOp`, `l1L2InnerEquiv`,
  `isMinOn_l1L2InnerQuad_iff_eq_symm`, `l1L2InnerStep`, `isMinOn_d_subproblem_l1L2InnerStep`,
  `isMinOn_v_subproblem_l1L2InnerStep`, `alg1ParamD`, `alg1ParamC`, `alg1ScaleTau`,
  `alg1ScaleTau_cubic`, `IsAlg1HUpdate`, `isMinOn_hSubproblem_of_isAlg1HUpdate`,
  `rho2_smul_b2_eq_of_isAlg1HUpdate`.
- Section 3, `\label{alg:boxtv}` (lines 207–225): `tvInnerOp`, `tvInnerEquiv`, `tvAdmmStep`,
  `isMinOn_tvObj_of_tvAdmmStep_eq_self`,
  `zero_mem_limitingSubdiff_constrainedTVObj_of_tvAdmmStep_eq_self`.

## Formalization Notes

- **Inner-loop variable index in `\label{alg:box}` (line 169)**: the pseudocode writes
  $v^{(k)} - e^{(k)}$ inside the inner $j$-loop where $v_{j+1}, e_{j+1}$ are updated at lines
  171–173; `l1L2InnerStep` uses the current inner iterates $v_j - e_j$.
- **Outer $\mathbf{h}$-update index in `\label{alg:box}` (line 191)**: the display for $D^{(k)}$
  writes $\mathbf{b}_2^{(k+1)}$ before line 178 defines $\mathbf{b}_2^{(k+1)}$; `alg1ParamD`
  evaluates $\|\nabla u^{(k+1)} + \mathbf{b}_2^{(k)}\|_2^3$ matching line 177.
- **Return subscript in `\label{alg:boxtv}` (line 224)**: writes $u^* = u^{(k)}$ for a single
  loop indexed by $j$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_08292

/-! ### 1. Inner ADMM Linear Operator and Quadratic Subproblem Optimality -/

section InnerLinearSystem

/-- Symmetric inner ADMM operator
$M = \lambda A^* A - (\rho_1 + \rho_2) \triangle + \rho_3 I$ on
`EuclideanSpace ℝ (Fin n × Fin m)`. -/
noncomputable def l1L2InnerOp {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam rho1 rho2 rho3 : ℝ) :
    EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  lam • (A.adjoint.comp A) - (rho1 + rho2) • laplacian2D n m +
    rho3 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin m))

/-- Definitional unfolding of `l1L2InnerOp`. -/
lemma l1L2InnerOp_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam rho1 rho2 rho3 : ℝ) :
    l1L2InnerOp A lam rho1 rho2 rho3 =
      lam • (A.adjoint.comp A) - (rho1 + rho2) • laplacian2D n m +
        rho3 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n × Fin m)) := rfl

/-- Pointwise evaluation of `l1L2InnerOp`. -/
@[simp, grind =]
lemma l1L2InnerOp_apply {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam rho1 rho2 rho3 : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2InnerOp A lam rho1 rho2 rho3 u =
      lam • A.adjoint (A u) - (rho1 + rho2) • laplacian2D n m u + rho3 • u := rfl

/-- Self-adjointness of `l1L2InnerOp`. -/
theorem isSelfAdjoint_l1L2InnerOp {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam rho1 rho2 rho3 : ℝ) :
    IsSelfAdjoint (l1L2InnerOp A lam rho1 rho2 rho3) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', l1L2InnerOp_def, map_add, map_sub,
    map_smul, map_smul, map_smul, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_laplacian2D n m),
    ContinuousLinearMap.adjoint_id]

/-- Quadratic form identity for `l1L2InnerOp`:
$\langle M u, u \rangle = \lambda \|Au\|^2 + (\rho_1 + \rho_2)\|\nabla u\|^2 + \rho_3 \|u\|^2$. -/
theorem inner_l1L2InnerOp_eq {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam rho1 rho2 rho3 : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    ⟪l1L2InnerOp A lam rho1 rho2 rho3 u, u⟫_ℝ =
      lam * ‖A u‖ ^ 2 + (rho1 + rho2) * ‖grad2D n m u‖ ^ 2 + rho3 * ‖u‖ ^ 2 := by
  rw [l1L2InnerOp_apply, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    inner_laplacian2D_eq_neg_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    conj_trivial, conj_trivial, conj_trivial]
  ring

/-- Coercivity lower bound $\rho_3 \|u\|^2 \le \langle M u, u \rangle$ for $\lambda \ge 0$ and
$\rho_1 + \rho_2 \ge 0$. -/
theorem rho3_mul_norm_sq_le_inner_l1L2InnerOp {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 : ℝ}
    (hlam : 0 ≤ lam) (hrho12 : 0 ≤ rho1 + rho2) (rho3 : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    rho3 * ‖u‖ ^ 2 ≤ ⟪l1L2InnerOp A lam rho1 rho2 rho3 u, u⟫_ℝ := by
  rw [inner_l1L2InnerOp_eq]
  nlinarith [sq_nonneg ‖A u‖, sq_nonneg ‖grad2D n m u‖]

/-- Trivial kernel $\ker M = \{0\}$ whenever $\lambda \ge 0$, $\rho_1 + \rho_2 \ge 0$, and
$\rho_3 > 0$. -/
theorem ker_l1L2InnerOp_eq_bot {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 rho3 : ℝ}
    (hlam : 0 ≤ lam) (hrho12 : 0 ≤ rho1 + rho2) (hrho3 : 0 < rho3) :
    LinearMap.ker (l1L2InnerOp A lam rho1 rho2 rho3).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hu' : l1L2InnerOp A lam rho1 rho2 rho3 u = 0 := hu
  have h0 : ⟪l1L2InnerOp A lam rho1 rho2 rho3 u, u⟫_ℝ = 0 := by
    rw [hu', inner_zero_left]
  have hle := rho3_mul_norm_sq_le_inner_l1L2InnerOp A hlam hrho12 rho3 u
  have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖u‖)))

/-- Bijectivity of `l1L2InnerOp` on the finite-dimensional grid space when $\lambda \ge 0$,
$\rho_1 + \rho_2 \ge 0$, and $\rho_3 > 0$. -/
theorem bijective_l1L2InnerOp {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 rho3 : ℝ}
    (hlam : 0 ≤ lam) (hrho12 : 0 ≤ rho1 + rho2) (hrho3 : 0 < rho3) :
    Function.Bijective (l1L2InnerOp A lam rho1 rho2 rho3) := by
  have hinj : Function.Injective (l1L2InnerOp A lam rho1 rho2 rho3).toLinearMap :=
    LinearMap.ker_eq_bot.mp (ker_l1L2InnerOp_eq_bot A hlam hrho12 hrho3)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Bundled linear equivalence for `l1L2InnerOp` whose `.symm` represents $M^{-1}$. -/
noncomputable def l1L2InnerEquiv {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 rho3 : ℝ}
    (hlam : 0 ≤ lam) (hrho12 : 0 ≤ rho1 + rho2) (hrho3 : 0 < rho3) :
    EuclideanSpace ℝ (Fin n × Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  LinearEquiv.ofBijective (l1L2InnerOp A lam rho1 rho2 rho3).toLinearMap
    (bijective_l1L2InnerOp A hlam hrho12 hrho3)

/-- Forward application of `l1L2InnerEquiv` equals `l1L2InnerOp`. -/
@[simp, grind =]
lemma l1L2InnerEquiv_apply {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 rho3 : ℝ}
    (hlam : 0 ≤ lam) (hrho12 : 0 ≤ rho1 + rho2) (hrho3 : 0 < rho3)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2InnerEquiv A hlam hrho12 hrho3 u = l1L2InnerOp A lam rho1 rho2 rho3 u := rfl

/-- Characterization of `(l1L2InnerEquiv A hlam hrho12 hrho3).symm y = u` as $M u = y$. -/
lemma l1L2InnerEquiv_symm_apply_eq_iff {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 rho3 : ℝ}
    (hlam : 0 ≤ lam) (hrho12 : 0 ≤ rho1 + rho2) (hrho3 : 0 < rho3)
    (y u : EuclideanSpace ℝ (Fin n × Fin m)) :
    (l1L2InnerEquiv A hlam hrho12 hrho3).symm y = u ↔
      l1L2InnerOp A lam rho1 rho2 rho3 u = y :=
  (l1L2InnerEquiv A hlam hrho12 hrho3).symm_apply_eq.trans eq_comm

/-- Smooth quadratic objective minimized at each inner $u$-subproblem of Algorithm 1. -/
noncomputable def l1L2InnerQuad {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F)
    (lam rho1 rho2 rho3 : ℝ)
    (dVar b1 h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (v e u : EuclideanSpace ℝ (Fin n × Fin m)) : ℝ :=
  (lam / 2) * ‖A u - d‖ ^ 2 +
    (rho1 / 2) * ‖grad2D n m u - dVar + b1‖ ^ 2 +
    (rho2 / 2) * ‖grad2D n m u - h + b2‖ ^ 2 +
    (rho3 / 2) * ‖u - v + e‖ ^ 2

/-- Definitional unfolding of `l1L2InnerQuad`. -/
lemma l1L2InnerQuad_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F)
    (lam rho1 rho2 rho3 : ℝ)
    (dVar b1 h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (v e u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2InnerQuad A d lam rho1 rho2 rho3 dVar b1 h b2 v e u =
      (lam / 2) * ‖A u - d‖ ^ 2 +
        (rho1 / 2) * ‖grad2D n m u - dVar + b1‖ ^ 2 +
        (rho2 / 2) * ‖grad2D n m u - h + b2‖ ^ 2 +
        (rho3 / 2) * ‖u - v + e‖ ^ 2 := rfl

private lemma l1L2InnerQuad_sub_eq {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F)
    (lam rho1 rho2 rho3 : ℝ)
    (dVar b1 h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (v e u w : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2InnerQuad A d lam rho1 rho2 rho3 dVar b1 h b2 v e w -
        l1L2InnerQuad A d lam rho1 rho2 rho3 dVar b1 h b2 v e u =
      ⟪l1L2InnerOp A lam rho1 rho2 rho3 u -
          (lam • A.adjoint d + rho1 • grad2DAdj n m (dVar - b1) +
            rho2 • grad2DAdj n m (h - b2) + rho3 • (v - e)), w - u⟫_ℝ +
        (lam / 2) * ‖A (w - u)‖ ^ 2 +
        ((rho1 + rho2) / 2) * ‖grad2D n m (w - u)‖ ^ 2 +
        (rho3 / 2) * ‖w - u‖ ^ 2 := by
  let δ := w - u
  have hA : ‖A w - d‖ ^ 2 - ‖A u - d‖ ^ 2 =
      2 * ⟪A.adjoint (A u - d), δ⟫_ℝ + ‖A δ‖ ^ 2 := by
    have hsplit : A w - d = (A u - d) + A δ := by
      simp only [δ, map_sub]; abel
    rw [hsplit, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hg1 : ‖grad2D n m w - dVar + b1‖ ^ 2 - ‖grad2D n m u - dVar + b1‖ ^ 2 =
      2 * ⟪grad2DAdj n m (grad2D n m u - dVar + b1), δ⟫_ℝ + ‖grad2D n m δ‖ ^ 2 := by
    have hsplit : grad2D n m w - dVar + b1 = (grad2D n m u - dVar + b1) + grad2D n m δ := by
      simp only [δ, map_sub]; abel
    rw [hsplit, norm_add_sq_real, inner_grad2DAdj_left]
    ring
  have hg2 : ‖grad2D n m w - h + b2‖ ^ 2 - ‖grad2D n m u - h + b2‖ ^ 2 =
      2 * ⟪grad2DAdj n m (grad2D n m u - h + b2), δ⟫_ℝ + ‖grad2D n m δ‖ ^ 2 := by
    have hsplit : grad2D n m w - h + b2 = (grad2D n m u - h + b2) + grad2D n m δ := by
      simp only [δ, map_sub]; abel
    rw [hsplit, norm_add_sq_real, inner_grad2DAdj_left]
    ring
  have hu : ‖w - v + e‖ ^ 2 - ‖u - v + e‖ ^ 2 =
      2 * ⟪u - v + e, δ⟫_ℝ + ‖δ‖ ^ 2 := by
    have hsplit : w - v + e = (u - v + e) + δ := by
      simp only [δ]; abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hres : l1L2InnerOp A lam rho1 rho2 rho3 u -
      (lam • A.adjoint d + rho1 • grad2DAdj n m (dVar - b1) +
        rho2 • grad2DAdj n m (h - b2) + rho3 • (v - e)) =
      lam • A.adjoint (A u - d) +
        rho1 • grad2DAdj n m (grad2D n m u - dVar + b1) +
        rho2 • grad2DAdj n m (grad2D n m u - h + b2) +
        rho3 • (u - v + e) := by
    rw [l1L2InnerOp_apply, laplacian2D_apply]
    simp only [map_sub, map_add, smul_sub, smul_add, smul_neg, add_smul]
    abel
  have hinner_e : ⟪u - v + e, δ⟫_ℝ = ⟪u - v, δ⟫_ℝ + ⟪e, δ⟫_ℝ := inner_add_left _ _ _
  rw [l1L2InnerQuad_def, l1L2InnerQuad_def, hres]
  simp only [inner_add_left, inner_smul_left, conj_trivial]
  dsimp only [δ] at hA hg1 hg2 hu hinner_e ⊢
  have h1 : (lam / 2) * (‖A w - d‖ ^ 2 - ‖A u - d‖ ^ 2) =
      lam * ⟪A.adjoint (A u - d), w - u⟫_ℝ + (lam / 2) * ‖A (w - u)‖ ^ 2 := by
    rw [hA]; ring
  have h2 : (rho1 / 2) * (‖grad2D n m w - dVar + b1‖ ^ 2 - ‖grad2D n m u - dVar + b1‖ ^ 2) =
      rho1 * ⟪grad2DAdj n m (grad2D n m u - dVar + b1), w - u⟫_ℝ +
        (rho1 / 2) * ‖grad2D n m (w - u)‖ ^ 2 := by
    rw [hg1]; ring
  have h3 : (rho2 / 2) * (‖grad2D n m w - h + b2‖ ^ 2 - ‖grad2D n m u - h + b2‖ ^ 2) =
      rho2 * ⟪grad2DAdj n m (grad2D n m u - h + b2), w - u⟫_ℝ +
        (rho2 / 2) * ‖grad2D n m (w - u)‖ ^ 2 := by
    rw [hg2]; ring
  have h4 : (rho3 / 2) * (‖w - v + e‖ ^ 2 - ‖u - v + e‖ ^ 2) =
      rho3 * (⟪u - v, w - u⟫_ℝ + ⟪e, w - u⟫_ℝ) + (rho3 / 2) * ‖w - u‖ ^ 2 := by
    rw [hu, hinner_e]; ring
  linarith [h1, h2, h3, h4]

/-- Unique global optimality of the $u_{j+1}$ update in Algorithm 1:
$u$ minimizes `l1L2InnerQuad` on `Set.univ` iff $u = M^{-1}(\mathrm{rhs})$. -/
theorem isMinOn_l1L2InnerQuad_iff_eq_symm {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    (dVar b1 h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (v e u : EuclideanSpace ℝ (Fin n × Fin m)) :
    IsMinOn (l1L2InnerQuad A d lam rho1 rho2 rho3 dVar b1 h b2 v e) Set.univ u ↔
      u = (l1L2InnerEquiv A hlam (add_nonneg hrho1 hrho2) hrho3).symm
        (lam • A.adjoint d + rho1 • grad2DAdj n m (dVar - b1) +
          rho2 • grad2DAdj n m (h - b2) + rho3 • (v - e)) := by
  let rhs := lam • A.adjoint d + rho1 • grad2DAdj n m (dVar - b1) +
    rho2 • grad2DAdj n m (h - b2) + rho3 • (v - e)
  rw [eq_comm, l1L2InnerEquiv_symm_apply_eq_iff]
  constructor
  · intro hmin
    let r := l1L2InnerOp A lam rho1 rho2 rho3 u - rhs
    let C : ℝ := (lam / 2) * ‖A‖ ^ 2 + ((rho1 + rho2) / 2) * ‖grad2DCLM n m‖ ^ 2 + rho3 / 2 + 1
    have hC_pos : 0 < C := by positivity
    let t : ℝ := 1 / (2 * C)
    have ht_pos : 0 < t := one_div_pos.mpr (by positivity)
    have hle : 0 ≤ l1L2InnerQuad A d lam rho1 rho2 rho3 dVar b1 h b2 v e (u - t • r) -
        l1L2InnerQuad A d lam rho1 rho2 rho3 dVar b1 h b2 v e u :=
      sub_nonneg.mpr (hmin (Set.mem_univ _))
    rw [l1L2InnerQuad_sub_eq] at hle
    have hδ : u - t • r - u = (-t) • r := by rw [sub_sub_cancel_left, neg_smul]
    have hnorm_neg_t : ‖-t‖ = t := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    simp only [hδ, inner_smul_right, map_smul, norm_smul, hnorm_neg_t] at hle
    have hA_bound : ‖A r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 := by
      rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.le_opNorm r)
    have hg_bound : ‖grad2D n m r‖ ^ 2 ≤ ‖grad2DCLM n m‖ ^ 2 * ‖r‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ((grad2DCLM n m).le_opNorm r)
    have hquad_le : (lam / 2) * (t * ‖A r‖) ^ 2 +
        ((rho1 + rho2) / 2) * (t * ‖grad2D n m r‖) ^ 2 + (rho3 / 2) * (t * ‖r‖) ^ 2 ≤
        t ^ 2 * C * ‖r‖ ^ 2 := by
      have h1 : (lam / 2) * (t * ‖A r‖) ^ 2 ≤ t ^ 2 * ((lam / 2) * ‖A‖ ^ 2) * ‖r‖ ^ 2 := by
        calc (lam / 2) * (t * ‖A r‖) ^ 2 = t ^ 2 * ((lam / 2) * ‖A r‖ ^ 2) := by ring
          _ ≤ t ^ 2 * ((lam / 2) * (‖A‖ ^ 2 * ‖r‖ ^ 2)) := by gcongr
          _ = t ^ 2 * ((lam / 2) * ‖A‖ ^ 2) * ‖r‖ ^ 2 := by ring
      have h2 : ((rho1 + rho2) / 2) * (t * ‖grad2D n m r‖) ^ 2 ≤
          t ^ 2 * (((rho1 + rho2) / 2) * ‖grad2DCLM n m‖ ^ 2) * ‖r‖ ^ 2 := by
        calc ((rho1 + rho2) / 2) * (t * ‖grad2D n m r‖) ^ 2 =
              t ^ 2 * (((rho1 + rho2) / 2) * ‖grad2D n m r‖ ^ 2) := by ring
          _ ≤ t ^ 2 * (((rho1 + rho2) / 2) * (‖grad2DCLM n m‖ ^ 2 * ‖r‖ ^ 2)) := by gcongr
          _ = t ^ 2 * (((rho1 + rho2) / 2) * ‖grad2DCLM n m‖ ^ 2) * ‖r‖ ^ 2 := by ring
      have h3 : (rho3 / 2) * (t * ‖r‖) ^ 2 ≤ t ^ 2 * (rho3 / 2 + 1) * ‖r‖ ^ 2 := by
        nlinarith [sq_nonneg t, sq_nonneg ‖r‖]
      dsimp only [C]; linarith
    have htC : t * (2 * C) = 1 := one_div_mul_cancel (by positivity)
    have hprod : t ^ 2 * C = t / 2 := by
      calc t ^ 2 * C = (t * (2 * C)) * (t / 2) := by ring
        _ = t / 2 := by rw [htC, one_mul]
    rw [hprod] at hquad_le
    rw [real_inner_self_eq_norm_sq] at hle
    have hsum : 0 ≤ -t * ‖r‖ ^ 2 + (t / 2) * ‖r‖ ^ 2 := by
      calc 0 ≤ -t * ‖r‖ ^ 2 + ((lam / 2) * (t * ‖A r‖) ^ 2 +
            ((rho1 + rho2) / 2) * (t * ‖grad2D n m r‖) ^ 2 + (rho3 / 2) * (t * ‖r‖) ^ 2) := by
            linarith only [hle]
        _ ≤ -t * ‖r‖ ^ 2 + (t / 2) * ‖r‖ ^ 2 := add_le_add_right hquad_le (-t * ‖r‖ ^ 2)
    have hr_sq : (t / 2) * ‖r‖ ^ 2 ≤ 0 := by
      have h1 : 0 ≤ -(t / 2) * ‖r‖ ^ 2 := by
        calc 0 ≤ -t * ‖r‖ ^ 2 + (t / 2) * ‖r‖ ^ 2 := hsum
          _ = -(t / 2) * ‖r‖ ^ 2 := by ring
      linarith only [h1]
    have hr0 : r = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hr_sq (half_pos ht_pos)) (sq_nonneg ‖r‖)))
    exact sub_eq_zero.mp hr0
  · intro heq w _
    dsimp only [Set.mem_ofPred_eq]
    rw [← sub_nonneg, l1L2InnerQuad_sub_eq, heq, sub_self, inner_zero_left, zero_add]
    have h1 : 0 ≤ (lam / 2) * ‖A (w - u)‖ ^ 2 := by positivity
    have h2 : 0 ≤ ((rho1 + rho2) / 2) * ‖grad2D n m (w - u)‖ ^ 2 := by positivity
    have h3 : 0 ≤ (rho3 / 2) * ‖w - u‖ ^ 2 := by positivity
    linarith

end InnerLinearSystem

/-! ### 2. Algorithm 1 Inner & Outer Updates and Cubic $\mathbf{h}$-Subproblem Optimality -/

section BoxL1L2Algorithm

/-- State tuple $(u_j, \mathbf{d}_j, v_j, (\mathbf{b}_1)_j, e_j)$ of the inner ADMM loop in
Algorithm 1. -/
abbrev BoxL1L2InnerState (n m : ℕ) :=
  EuclideanSpace ℝ (Fin n × Fin m) ×
    EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ×
    EuclideanSpace ℝ (Fin n × Fin m) ×
    EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ×
    EuclideanSpace ℝ (Fin n × Fin m)

/-- Single inner ADMM iteration $(u_j, \mathbf{d}_j, v_j, (\mathbf{b}_1)_j, e_j) \mapsto
(u_{j+1}, \mathbf{d}_{j+1}, v_{j+1}, (\mathbf{b}_1)_{j+1}, e_{j+1})$ of Algorithm 1. -/
noncomputable def l1L2InnerStep {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    (h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (s : BoxL1L2InnerState n m) : BoxL1L2InnerState n m :=
  let uNext := (l1L2InnerEquiv A hlam (add_nonneg hrho1 hrho2) hrho3).symm
    (lam • A.adjoint d + rho1 • grad2DAdj n m (s.2.1 - s.2.2.2.1) +
      rho2 • grad2DAdj n m (h - b2) + rho3 • (s.2.2.1 - s.2.2.2.2))
  let dNext := EuclideanSpace.softThreshold ((rho1 * ‖h‖)⁻¹) (grad2D n m uNext + s.2.2.2.1)
  let vNext := boxProj α β (uNext + s.2.2.2.2)
  let b1Next := s.2.2.2.1 + grad2D n m uNext - dNext
  let eNext := s.2.2.2.2 + uNext - vNext
  (uNext, dNext, vNext, b1Next, eNext)

/-- Definitional unfolding of `l1L2InnerStep`. -/
lemma l1L2InnerStep_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    (h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2)) :
    l1L2InnerStep A d α β hlam hrho1 hrho2 hrho3 h b2 = fun s ↦
      let uNext := (l1L2InnerEquiv A hlam (add_nonneg hrho1 hrho2) hrho3).symm
        (lam • A.adjoint d + rho1 • grad2DAdj n m (s.2.1 - s.2.2.2.1) +
          rho2 • grad2DAdj n m (h - b2) + rho3 • (s.2.2.1 - s.2.2.2.2))
      let dNext := EuclideanSpace.softThreshold ((rho1 * ‖h‖)⁻¹) (grad2D n m uNext + s.2.2.2.1)
      let vNext := boxProj α β (uNext + s.2.2.2.2)
      let b1Next := s.2.2.2.1 + grad2D n m uNext - dNext
      let eNext := s.2.2.2.2 + uNext - vNext
      (uNext, dNext, vNext, b1Next, eNext) := rfl

/-- Pointwise evaluation of `l1L2InnerStep`. -/
@[simp, grind =]
lemma l1L2InnerStep_apply {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    (h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (s : BoxL1L2InnerState n m) :
    l1L2InnerStep A d α β hlam hrho1 hrho2 hrho3 h b2 s =
      let uNext := (l1L2InnerEquiv A hlam (add_nonneg hrho1 hrho2) hrho3).symm
        (lam • A.adjoint d + rho1 • grad2DAdj n m (s.2.1 - s.2.2.2.1) +
          rho2 • grad2DAdj n m (h - b2) + rho3 • (s.2.2.1 - s.2.2.2.2))
      let dNext := EuclideanSpace.softThreshold ((rho1 * ‖h‖)⁻¹) (grad2D n m uNext + s.2.2.2.1)
      let vNext := boxProj α β (uNext + s.2.2.2.2)
      let b1Next := s.2.2.2.1 + grad2D n m uNext - dNext
      let eNext := s.2.2.2.2 + uNext - vNext
      (uNext, dNext, vNext, b1Next, eNext) := rfl

/-- Global optimality of $\mathbf{d}_{j+1}$ in `l1L2InnerStep` for the $\ell_1$-penalized proximal
subproblem when $\rho_1 > 0$ and $\|\mathbf{h}\|_2 > 0$. -/
theorem isMinOn_d_subproblem_l1L2InnerStep {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 < rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    {h : EuclideanSpace ℝ (Fin n × Fin m × Fin 2)} (hh : 0 < ‖h‖)
    (b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (s : BoxL1L2InnerState n m) :
    IsMinOn (fun z : EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ↦
        EuclideanSpace.l1Norm z / ‖h‖ +
          (rho1 / 2) * ‖z - (grad2D n m (l1L2InnerStep A d α β hlam hrho1.le hrho2 hrho3 h b2 s).1 +
            s.2.2.2.1)‖ ^ 2)
      Set.univ (l1L2InnerStep A d α β hlam hrho1.le hrho2 hrho3 h b2 s).2.1 := by
  let uNext := (l1L2InnerStep A d α β hlam hrho1.le hrho2 hrho3 h b2 s).1
  let y := grad2D n m uNext + s.2.2.2.1
  let μ := (rho1 * ‖h‖)⁻¹
  have hμ : 0 ≤ μ := inv_nonneg.mpr (mul_nonneg hrho1.le hh.le)
  have hprox := isMinOn_l1Norm_proximal_softThreshold hμ y
  intro z _
  have hle : (1 / 2 : ℝ) * ‖y - EuclideanSpace.softThreshold μ y‖ ^ 2 +
      μ * EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y) ≤
      (1 / 2 : ℝ) * ‖y - z‖ ^ 2 + μ * EuclideanSpace.l1Norm z := hprox (Set.mem_univ z)
  have hscale := mul_le_mul_of_nonneg_left hle hrho1.le
  have hmul_μ : rho1 * μ = ‖h‖⁻¹ := by
    dsimp only [μ]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hrho1.ne', one_mul]
  have hnorm1 : ‖y - EuclideanSpace.softThreshold μ y‖ ^ 2 =
      ‖EuclideanSpace.softThreshold μ y - y‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm2 : ‖y - z‖ ^ 2 = ‖z - y‖ ^ 2 := by rw [norm_sub_rev]
  have hrhs1 : rho1 * ((1 / 2 : ℝ) * ‖y - EuclideanSpace.softThreshold μ y‖ ^ 2 +
      μ * EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y)) =
      EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y) / ‖h‖ +
        (rho1 / 2) * ‖EuclideanSpace.softThreshold μ y - y‖ ^ 2 := by
    calc rho1 * ((1 / 2 : ℝ) * ‖y - EuclideanSpace.softThreshold μ y‖ ^ 2 +
          μ * EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y))
        = (rho1 * μ) * EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y) +
            (rho1 / 2) * ‖y - EuclideanSpace.softThreshold μ y‖ ^ 2 := by ring
      _ = EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y) / ‖h‖ +
            (rho1 / 2) * ‖EuclideanSpace.softThreshold μ y - y‖ ^ 2 := by
          rw [hmul_μ, hnorm1, ← div_eq_inv_mul]
  have hrhs2 : rho1 * ((1 / 2 : ℝ) * ‖y - z‖ ^ 2 + μ * EuclideanSpace.l1Norm z) =
      EuclideanSpace.l1Norm z / ‖h‖ + (rho1 / 2) * ‖z - y‖ ^ 2 := by
    calc rho1 * ((1 / 2 : ℝ) * ‖y - z‖ ^ 2 + μ * EuclideanSpace.l1Norm z)
        = (rho1 * μ) * EuclideanSpace.l1Norm z + (rho1 / 2) * ‖y - z‖ ^ 2 := by ring
      _ = EuclideanSpace.l1Norm z / ‖h‖ + (rho1 / 2) * ‖z - y‖ ^ 2 := by
          rw [hmul_μ, hnorm2, ← div_eq_inv_mul]
  have hd : (l1L2InnerStep A d α β hlam hrho1.le hrho2 hrho3 h b2 s).2.1 =
      EuclideanSpace.softThreshold μ y := rfl
  dsimp only [Set.mem_ofPred_eq]
  rw [hd]
  change EuclideanSpace.l1Norm (EuclideanSpace.softThreshold μ y) / ‖h‖ +
      (rho1 / 2) * ‖EuclideanSpace.softThreshold μ y - y‖ ^ 2 ≤
    EuclideanSpace.l1Norm z / ‖h‖ + (rho1 / 2) * ‖z - y‖ ^ 2
  rw [← hrhs1, ← hrhs2]; exact hscale

/-- Global optimality of $v_{j+1}$ in `l1L2InnerStep` on `boxSet α β` when $\alpha \le \beta$ and
$\rho_3 > 0$. -/
theorem isMinOn_v_subproblem_l1L2InnerStep {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {α β : ℝ} (hαβ : α ≤ β)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    (h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (s : BoxL1L2InnerState n m) :
    IsMinOn (fun z : EuclideanSpace ℝ (Fin n × Fin m) ↦
        (rho3 / 2) * ‖z - ((l1L2InnerStep A d α β hlam hrho1 hrho2 hrho3 h b2 s).1 +
          s.2.2.2.2)‖ ^ 2)
      (boxSet α β) (l1L2InnerStep A d α β hlam hrho1 hrho2 hrho3 h b2 s).2.2.1 := by
  have hmin := (isMinOn_norm_sq_iff_eq_boxProj hαβ
    ((l1L2InnerStep A d α β hlam hrho1 hrho2 hrho3 h b2 s).1 + s.2.2.2.2)
    (l1L2InnerStep A d α β hlam hrho1 hrho2 hrho3 h b2 s).2.2.1).mpr rfl
  intro z hz
  exact mul_le_mul_of_nonneg_left (hmin.2 hz) (by positivity)

/-- Cubic parameter $D(a, \rho_2, r) = (\rho_2 r^3)^{-1} a$ in the outer $\mathbf{h}$-update of
Algorithm 1. -/
noncomputable def alg1ParamD (a rho2 r : ℝ) : ℝ := (rho2 * r ^ 3)⁻¹ * a

/-- Definitional unfolding of `alg1ParamD`. -/
lemma alg1ParamD_def (a rho2 r : ℝ) : alg1ParamD a rho2 r = (rho2 * r ^ 3)⁻¹ * a := rfl

/-- Nonnegativity of `alg1ParamD a rho2 r` when $0 \le a$, $0 \le \rho_2$, and $0 \le r$. -/
lemma alg1ParamD_nonneg {a rho2 r : ℝ} (ha : 0 ≤ a) (hrho : 0 ≤ rho2) (hr : 0 ≤ r) :
    0 ≤ alg1ParamD a rho2 r := by
  rw [alg1ParamD_def]; positivity

/-- Cardano discriminant root
$C(D) = \left(\frac{27 D + 2 + \sqrt{(27 D + 2)^2 - 4}}{2}\right)^{1/3}$ in Algorithm 1. -/
noncomputable def alg1ParamC (D : ℝ) : ℝ :=
  ((27 * D + 2 + Real.sqrt ((27 * D + 2) ^ 2 - 4)) / 2) ^ ((1 / 3 : ℝ))

/-- Definitional unfolding of `alg1ParamC`. -/
lemma alg1ParamC_def (D : ℝ) :
    alg1ParamC D = ((27 * D + 2 + Real.sqrt ((27 * D + 2) ^ 2 - 4)) / 2) ^ ((1 / 3 : ℝ)) := rfl

/-- Outer $\mathbf{h}$-update scaling factor $\tau(D) = \frac{1}{3}(C(D) + 1 + C(D)^{-1})$ in
Algorithm 1. -/
noncomputable def alg1ScaleTau (D : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (alg1ParamC D + 1 + (alg1ParamC D)⁻¹)

/-- Definitional unfolding of `alg1ScaleTau`. -/
lemma alg1ScaleTau_def (D : ℝ) :
    alg1ScaleTau D = (1 / 3 : ℝ) * (alg1ParamC D + 1 + (alg1ParamC D)⁻¹) := rfl

private lemma alg1_radicand_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ (27 * D + 2) ^ 2 - 4 := by
  nlinarith

private lemma alg1_base_ge_one {D : ℝ} (hD : 0 ≤ D) :
    1 ≤ (27 * D + 2 + Real.sqrt ((27 * D + 2) ^ 2 - 4)) / 2 := by
  have hsqrt : 0 ≤ Real.sqrt ((27 * D + 2) ^ 2 - 4) := Real.sqrt_nonneg _
  linarith

/-- For $D \ge 0$, `alg1ParamC D ≥ 1`. -/
theorem alg1ParamC_ge_one {D : ℝ} (hD : 0 ≤ D) : 1 ≤ alg1ParamC D := by
  rw [alg1ParamC_def]
  exact Real.one_le_rpow (alg1_base_ge_one hD) (by norm_num)

/-- At $D = 0$, `alg1ParamC 0 = 1`. -/
theorem alg1ParamC_zero : alg1ParamC 0 = 1 := by
  rw [alg1ParamC_def]; norm_num

/-- Cube of `alg1ParamC D` equals $(27 D + 2 + \sqrt{(27 D + 2)^2 - 4}) / 2$. -/
lemma alg1ParamC_pow_three {D : ℝ} (hD : 0 ≤ D) :
    alg1ParamC D ^ 3 = (27 * D + 2 + Real.sqrt ((27 * D + 2) ^ 2 - 4)) / 2 := by
  have hx : 0 ≤ (27 * D + 2 + Real.sqrt ((27 * D + 2) ^ 2 - 4)) / 2 :=
    zero_le_one.trans (alg1_base_ge_one hD)
  rw [alg1ParamC_def, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Sum of cubes $C(D)^3 + C(D)^{-3} = 27 D + 2$ for $D \ge 0$. -/
lemma alg1ParamC_cube_add_inv_cube {D : ℝ} (hD : 0 ≤ D) :
    alg1ParamC D ^ 3 + (alg1ParamC D)⁻¹ ^ 3 = 27 * D + 2 := by
  set S : ℝ := 27 * D + 2
  set R : ℝ := Real.sqrt (S ^ 2 - 4)
  have hR2 : R ^ 2 = S ^ 2 - 4 := Real.sq_sqrt (alg1_radicand_nonneg hD)
  have hC3 : alg1ParamC D ^ 3 = (S + R) / 2 := alg1ParamC_pow_three hD
  have hSR_pos : 0 < S + R := by linarith [alg1_base_ge_one hD]
  have hprod : ((S + R) / 2) * ((S - R) / 2) = 1 := by
    calc ((S + R) / 2) * ((S - R) / 2) = (S ^ 2 - R ^ 2) / 4 := by ring
      _ = 1 := by rw [hR2]; ring
  have hCinv3 : (alg1ParamC D)⁻¹ ^ 3 = (S - R) / 2 := by
    rw [inv_pow, hC3]
    exact inv_eq_of_mul_eq_one_right hprod
  rw [hC3, hCinv3]; ring

/-- For $D \ge 0$, `alg1ScaleTau D ≥ 1`. -/
theorem alg1ScaleTau_ge_one {D : ℝ} (hD : 0 ≤ D) : 1 ≤ alg1ScaleTau D := by
  have hC : 0 < alg1ParamC D := zero_lt_one.trans_le (alg1ParamC_ge_one hD)
  have hamgm : 2 ≤ alg1ParamC D + (alg1ParamC D)⁻¹ := by
    have hsq : 0 ≤ (alg1ParamC D - 1) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ alg1ParamC D * (alg1ParamC D + (alg1ParamC D)⁻¹ - 2) := by
      have : alg1ParamC D * (alg1ParamC D + (alg1ParamC D)⁻¹ - 2) =
          (alg1ParamC D - 1) ^ 2 := by field_simp; ring
      linarith
    have hge : 0 ≤ alg1ParamC D + (alg1ParamC D)⁻¹ - 2 := nonneg_of_mul_nonneg_right hmul hC
    linarith
  rw [alg1ScaleTau_def]; linarith

/-- At $D = 0$, `alg1ScaleTau 0 = 1`. -/
theorem alg1ScaleTau_zero : alg1ScaleTau 0 = 1 := by
  rw [alg1ScaleTau_def, alg1ParamC_zero]; norm_num

/-- Exact depressed cubic identity $\tau(D)^3 - \tau(D)^2 - D = 0$ for all $D \ge 0$. -/
theorem alg1ScaleTau_cubic {D : ℝ} (hD : 0 ≤ D) :
    alg1ScaleTau D ^ 3 - alg1ScaleTau D ^ 2 - D = 0 := by
  have hC : 0 < alg1ParamC D := zero_lt_one.trans_le (alg1ParamC_ge_one hD)
  have hcube : alg1ParamC D ^ 3 + (alg1ParamC D)⁻¹ ^ 3 = 27 * D + 2 :=
    alg1ParamC_cube_add_inv_cube hD
  have hpoly : 27 * (alg1ScaleTau D ^ 3 - alg1ScaleTau D ^ 2 - D) =
      (alg1ParamC D ^ 3 + (alg1ParamC D)⁻¹ ^ 3) - (27 * D + 2) := by
    rw [alg1ScaleTau_def]
    field_simp [hC.ne']
    ring
  linarith

/-- Radial first-order optimality of $t = \tau(D(a, \rho_2, r)) r$:
$\rho_2 (t - r) = a / t^2$ for $a \ge 0$, $\rho_2 > 0$, $r > 0$. -/
theorem alg1ScaleTau_optimality {a rho2 r : ℝ} (ha : 0 ≤ a) (hrho : 0 < rho2) (hr : 0 < r) :
    0 < alg1ScaleTau (alg1ParamD a rho2 r) * r ∧
      rho2 * (alg1ScaleTau (alg1ParamD a rho2 r) * r - r) =
        a / (alg1ScaleTau (alg1ParamD a rho2 r) * r) ^ 2 := by
  have hD : 0 ≤ alg1ParamD a rho2 r := alg1ParamD_nonneg ha hrho.le hr.le
  have htau1 : 1 ≤ alg1ScaleTau (alg1ParamD a rho2 r) := alg1ScaleTau_ge_one hD
  have htau : 0 < alg1ScaleTau (alg1ParamD a rho2 r) := zero_lt_one.trans_le htau1
  have ht : 0 < alg1ScaleTau (alg1ParamD a rho2 r) * r := mul_pos htau hr
  refine ⟨ht, ?_⟩
  have hcub := alg1ScaleTau_cubic hD
  rw [alg1ParamD_def] at hcub
  set τ := alg1ScaleTau (alg1ParamD a rho2 r)
  have hD_eq : τ ^ 3 - τ ^ 2 = (rho2 * r ^ 3)⁻¹ * a := sub_eq_zero.mp hcub
  have hmul : rho2 * r ^ 3 * (τ ^ 3 - τ ^ 2) = a := by
    rw [hD_eq, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hrho.ne' (pow_ne_zero 3 hr.ne')), one_mul]
  rw [eq_div_iff (pow_ne_zero 2 ht.ne')]
  calc rho2 * (τ * r - r) * (τ * r) ^ 2 = rho2 * r ^ 3 * (τ ^ 3 - τ ^ 2) := by ring
    _ = a := hmul

/-- Predicate specifying that $\mathbf{h}'$ is produced from $\mathbf{z} = \nabla u + \mathbf{b}_2$
with $a = \|\nabla u\|_1 \ge 0$ and penalty $\rho_2 > 0$ by the Algorithm 1 $\mathbf{h}$-update
rule. -/
def IsAlg1HUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a rho2 : ℝ) (z h' : E) : Prop :=
  (z ≠ 0 → h' = alg1ScaleTau (alg1ParamD a rho2 ‖z‖) • z) ∧
    (z = 0 → ‖h'‖ ^ 3 = rho2⁻¹ * a)

/-- Definitional unfolding of `IsAlg1HUpdate`. -/
lemma isAlg1HUpdate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a rho2 : ℝ) (z h' : E) :
    IsAlg1HUpdate a rho2 z h' =
      ((z ≠ 0 → h' = alg1ScaleTau (alg1ParamD a rho2 ‖z‖) • z) ∧
        (z = 0 → ‖h'‖ ^ 3 = rho2⁻¹ * a)) := rfl

/-- Norm lower bound $\|\mathbf{z}\| \le \|\mathbf{h}'\|$ for any `IsAlg1HUpdate`. -/
theorem norm_le_of_isAlg1HUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a rho2 : ℝ} (ha : 0 ≤ a) (hrho : 0 < rho2) {z h' : E}
    (hupd : IsAlg1HUpdate a rho2 z h') :
    ‖z‖ ≤ ‖h'‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [hupd.1 hz, norm_smul, Real.norm_of_nonneg
      (zero_le_one.trans (alg1ScaleTau_ge_one (alg1ParamD_nonneg ha hrho.le (norm_nonneg z))))]
    exact le_mul_of_one_le_left (norm_nonneg z)
      (alg1ScaleTau_ge_one (alg1ParamD_nonneg ha hrho.le (norm_nonneg z)))

/-- Dual first-order optimality identity $\rho_2 (\mathbf{h}' - \mathbf{z}) =
(a / \|\mathbf{h}'\|^3) \mathbf{h}'$ for any `IsAlg1HUpdate`. -/
theorem rho2_smul_sub_eq_of_isAlg1HUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a rho2 : ℝ} (ha : 0 ≤ a) (hrho : 0 < rho2) {z h' : E}
    (hupd : IsAlg1HUpdate a rho2 z h') :
    rho2 • (h' - z) = (a / ‖h'‖ ^ 3) • h' := by
  by_cases hz : z = 0
  · subst hz
    have hcube : ‖h'‖ ^ 3 = rho2⁻¹ * a := hupd.2 rfl
    rcases eq_or_ne h' 0 with rfl | hh'
    · simp
    · have ha' : rho2 * ‖h'‖ ^ 3 = a := by
        rw [hcube, ← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul]
      have hdiv : a / ‖h'‖ ^ 3 = rho2 :=
        (div_eq_iff (pow_ne_zero 3 (norm_ne_zero_iff.mpr hh'))).mpr (by linarith)
      rw [sub_zero, hdiv]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set τ := alg1ScaleTau (alg1ParamD a rho2 ‖z‖)
    have hh'_eq : h' = τ • z := hupd.1 hz
    have hopt := alg1ScaleTau_optimality ha hrho hr
    have hτ_pos : 0 < τ :=
      zero_lt_one.trans_le (alg1ScaleTau_ge_one (alg1ParamD_nonneg ha hrho.le hr.le))
    have hnorm_h' : ‖h'‖ = τ * ‖z‖ := by
      rw [hh'_eq, norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hcoeff : rho2 * (τ - 1) = (a / ‖h'‖ ^ 3) * τ := by
      rw [hnorm_h', div_mul_eq_mul_div,
        eq_div_iff (pow_ne_zero 3 (mul_pos hτ_pos hr).ne')]
      have h1 : rho2 * (τ * ‖z‖ - ‖z‖) * (τ * ‖z‖) ^ 2 = a :=
        (eq_div_iff (pow_ne_zero 2 (mul_pos hτ_pos hr).ne')).mp hopt.2
      calc rho2 * (τ - 1) * (τ * ‖z‖) ^ 3
          = (rho2 * (τ * ‖z‖ - ‖z‖) * (τ * ‖z‖) ^ 2) * τ := by ring
        _ = a * τ := by rw [h1]
    calc rho2 • (h' - z) = rho2 • (τ • z - (1 : ℝ) • z) := by rw [hh'_eq, one_smul]
      _ = (rho2 * (τ - 1)) • z := by rw [← sub_smul, smul_smul]
      _ = ((a / ‖h'‖ ^ 3) * τ) • z := by rw [hcoeff]
      _ = (a / ‖h'‖ ^ 3) • h' := by rw [hh'_eq, smul_smul]

/-- Consequent dual variable relation $\rho_2 \mathbf{b}_2^+ = -(a / \|\mathbf{h}'\|^3) \mathbf{h}'$
when $\mathbf{b}_2^+ = \mathbf{z} - \mathbf{h}'$. -/
theorem rho2_smul_b2_eq_of_isAlg1HUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a rho2 : ℝ} (ha : 0 ≤ a) (hrho : 0 < rho2) {z h' : E}
    (hupd : IsAlg1HUpdate a rho2 z h') :
    rho2 • (z - h') = -((a / ‖h'‖ ^ 3) • h') := by
  have h := rho2_smul_sub_eq_of_isAlg1HUpdate ha hrho hupd
  calc rho2 • (z - h') = -(rho2 • (h' - z)) := by rw [← neg_sub, smul_neg]
    _ = -((a / ‖h'‖ ^ 3) • h') := by rw [h]

private lemma radial_hSubproblem_diff {a rho2 r t s : ℝ} (hs : 0 < s)
    (hopt : a = rho2 * t ^ 2 * (t - r)) :
    (a / s + (rho2 / 2) * (s - r) ^ 2) - (a / t + (rho2 / 2) * (t - r) ^ 2) =
      rho2 * (s - t) ^ 2 * (s + 2 * (t - r)) / (2 * s) := by
  rw [hopt]; field_simp [hs.ne']; ring

/-- Global optimality of $\mathbf{h}'$ on $\{h \in E \mid h \ne 0\}$ for the outer
$\mathbf{h}$-subproblem $h \mapsto \frac{a}{\|h\|_2} + \frac{\rho_2}{2}\|h - \mathbf{z}\|_2^2$.
-/
theorem isMinOn_hSubproblem_of_isAlg1HUpdate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a rho2 : ℝ} (ha : 0 ≤ a) (hrho : 0 < rho2) {z h' : E}
    (hupd : IsAlg1HUpdate a rho2 z h') :
    IsMinOn (fun h : E ↦ a / ‖h‖ + (rho2 / 2) * ‖h - z‖ ^ 2) {h : E | h ≠ 0} h' := by
  intro h hh
  have hs : 0 < ‖h‖ := norm_pos_iff.mpr hh
  by_cases hz : z = 0
  · subst hz
    have hcube : ‖h'‖ ^ 3 = rho2⁻¹ * a := hupd.2 rfl
    have ha' : a = rho2 * ‖h'‖ ^ 2 * (‖h'‖ - 0) := by
      calc a = rho2 * (rho2⁻¹ * a) := by rw [← mul_assoc, mul_inv_cancel₀ hrho.ne', one_mul]
        _ = rho2 * ‖h'‖ ^ 3 := by rw [hcube]
        _ = rho2 * ‖h'‖ ^ 2 * (‖h'‖ - 0) := by ring
    have hdiff := radial_hSubproblem_diff (r := 0) (t := ‖h'‖) hs ha'
    simp only [sub_zero] at hdiff ⊢
    have hnonneg : 0 ≤ rho2 * (‖h‖ - ‖h'‖) ^ 2 * (‖h‖ + 2 * ‖h'‖) / (2 * ‖h‖) := by
      have : 0 ≤ ‖h'‖ := norm_nonneg _
      positivity
    dsimp only [Set.mem_ofPred_eq]
    linarith
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set τ := alg1ScaleTau (alg1ParamD a rho2 ‖z‖)
    have hh'_eq : h' = τ • z := hupd.1 hz
    have hτ1 : 1 ≤ τ := alg1ScaleTau_ge_one (alg1ParamD_nonneg ha hrho.le hr.le)
    have hτ : 0 < τ := zero_lt_one.trans_le hτ1
    have ht : ‖h'‖ = τ * ‖z‖ := by rw [hh'_eq, norm_smul, Real.norm_of_nonneg hτ.le]
    have hopt := alg1ScaleTau_optimality ha hrho hr
    have ha' : a = rho2 * ‖h'‖ ^ 2 * (‖h'‖ - ‖z‖) := by
      have h1 : rho2 * (τ * ‖z‖ - ‖z‖) * (τ * ‖z‖) ^ 2 = a :=
        (eq_div_iff (pow_ne_zero 2 (mul_pos hτ hr).ne')).mp hopt.2
      rw [ht]; linarith [show rho2 * (τ * ‖z‖) ^ 2 * (τ * ‖z‖ - ‖z‖) =
        rho2 * (τ * ‖z‖ - ‖z‖) * (τ * ‖z‖) ^ 2 by ring]
    have hcs : (‖h‖ - ‖z‖) ^ 2 ≤ ‖h - z‖ ^ 2 := by
      rw [norm_sub_sq_real]
      nlinarith [real_inner_le_norm h z]
    have hh'_z : ‖h' - z‖ ^ 2 = (‖h'‖ - ‖z‖) ^ 2 := by
      have hvec : h' - z = (τ - 1) • z := by rw [hh'_eq, sub_smul, one_smul]
      rw [hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ1), ht]; ring
    have hdiff := radial_hSubproblem_diff (r := ‖z‖) (t := ‖h'‖) hs ha'
    have htr : 0 ≤ ‖h'‖ - ‖z‖ := by rw [ht]; nlinarith
    have hnonneg : 0 ≤ rho2 * (‖h‖ - ‖h'‖) ^ 2 * (‖h‖ + 2 * (‖h'‖ - ‖z‖)) / (2 * ‖h‖) := by
      positivity
    dsimp only [Set.mem_ofPred_eq]
    nlinarith [hcs, hh'_z]

end BoxL1L2Algorithm

/-! ### 3. Algorithm 2: Box-Constrained TV Minimization ADMM -/

section BoxTVAlgorithm

/-- Symmetric inner linear operator $M_{TV} = \lambda A^* A - \rho_1 \triangle + \rho_2 I$ for
Algorithm 2. -/
noncomputable def tvInnerOp {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam rho1 rho2 : ℝ) :
    EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  l1L2InnerOp A lam rho1 0 rho2

/-- Inverse linear equivalence for $M_{TV} = \lambda A^* A - \rho_1 \triangle + \rho_2 I$. -/
noncomputable def tvInnerEquiv {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam rho1 rho2 : ℝ}
    (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 < rho2) :
    EuclideanSpace ℝ (Fin n × Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  l1L2InnerEquiv A hlam (add_nonneg hrho1 le_rfl) hrho2

/-- State tuple $(u_j, \mathbf{h}_j, \mathbf{b}_j, v_j, e_j)$ of Algorithm 2. -/
abbrev BoxTVState (n m : ℕ) :=
  EuclideanSpace ℝ (Fin n × Fin m) ×
    EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ×
    EuclideanSpace ℝ (Fin n × Fin m × Fin 2) ×
    EuclideanSpace ℝ (Fin n × Fin m) ×
    EuclideanSpace ℝ (Fin n × Fin m)

/-- Single ADMM iteration $(u_j, \mathbf{h}_j, \mathbf{b}_j, v_j, e_j) \mapsto
(u_{j+1}, \mathbf{h}_{j+1}, \mathbf{b}_{j+1}, v_{j+1}, e_{j+1})$ of Algorithm 2. -/
noncomputable def tvAdmmStep {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam rho1 rho2 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 ≤ rho1) (hrho2 : 0 < rho2)
    (s : BoxTVState n m) : BoxTVState n m :=
  let uNext := (tvInnerEquiv A hlam hrho1 hrho2).symm
    (lam • A.adjoint d + rho1 • grad2DAdj n m (s.2.1 - s.2.2.1) +
      rho2 • (s.2.2.2.1 - s.2.2.2.2))
  let hNext := EuclideanSpace.softThreshold rho1⁻¹ (grad2D n m uNext + s.2.2.1)
  let bNext := s.2.2.1 + grad2D n m uNext - hNext
  let vNext := boxProj α β (uNext + s.2.2.2.2)
  let eNext := s.2.2.2.2 + uNext - vNext
  (uNext, hNext, bNext, vNext, eNext)

/-- Global constrained optimality of any fixed point of `tvAdmmStep`: if
`tvAdmmStep A d α β hlam hrho1.le hrho2 s = s` with $\lambda \ge 0$, $\rho_1 > 0$, $\rho_2 > 0$,
and $\alpha \le \beta$, then $s.1 \in [\alpha, \beta]^{nm}$ minimizes `tvObj A d lam` globally
on `boxSet α β`. -/
theorem isMinOn_tvObj_of_tvAdmmStep_eq_self {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {α β : ℝ} (hαβ : α ≤ β)
    {lam rho1 rho2 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 < rho1) (hrho2 : 0 < rho2)
    {s : BoxTVState n m}
    (hfp : tvAdmmStep A d α β hlam hrho1.le hrho2 s = s) :
    s.1 ∈ boxSet α β ∧ IsMinOn (tvObj A d lam) (boxSet α β) s.1 := by
  rcases s with ⟨u, h, b, v, e⟩
  have hu_eq : (tvInnerEquiv A hlam hrho1.le hrho2).symm
      (lam • A.adjoint d + rho1 • grad2DAdj n m (h - b) + rho2 • (v - e)) = u :=
    congrArg Prod.fst hfp
  have hh_eq : EuclideanSpace.softThreshold rho1⁻¹ (grad2D n m u + b) = h := by
    have h1 := congrArg (fun x ↦ x.2.1) hfp; dsimp only [tvAdmmStep] at h1; rw [hu_eq] at h1
    exact h1
  have hb_eq : b + grad2D n m u - h = b := by
    have h1 := congrArg (fun x ↦ x.2.2.1) hfp; dsimp only [tvAdmmStep] at h1
    rw [hu_eq, hh_eq] at h1; exact h1
  have hv_eq : boxProj α β (u + e) = v := by
    have h1 := congrArg (fun x ↦ x.2.2.2.1) hfp; dsimp only [tvAdmmStep] at h1
    rw [hu_eq] at h1; exact h1
  have he_eq : e + u - v = e := by
    have h1 := congrArg (fun x ↦ x.2.2.2.2) hfp; dsimp only [tvAdmmStep] at h1
    rw [hu_eq, hv_eq] at h1; exact h1
  have huv : v = u := by
    have h1 : e + u - v - e = u - v := by abel
    rw [he_eq, sub_self] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  have hhg : h = grad2D n m u := by
    have h1 : b + grad2D n m u - h - b = grad2D n m u - h := by abel
    rw [hb_eq, sub_self] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  have hbox : boxProj α β (u + e) = u := hv_eq.trans huv
  have hu_mem : u ∈ boxSet α β := by rw [← hbox]; exact boxProj_mem_boxSet hαβ _
  have hnorm_cone := (boxProj_add_eq_self_iff_mem_frechetNormalCone hαβ u e).mp hbox
  have he_var : ∀ w ∈ boxSet α β, ⟪e, w - u⟫_ℝ ≤ 0 :=
    (innerSL_mem_frechetNormalCone_boxSet_iff.mp hnorm_cone).2
  have hsoft : grad2D n m u = EuclideanSpace.softThreshold rho1⁻¹ (grad2D n m u + b) :=
    (hh_eq.trans hhg).symm
  have hprox := (proximal_l1Norm_le_forall_iff_eq_softThreshold
    (inv_nonneg.mpr hrho1.le) (grad2D n m u + b) (grad2D n m u)).mpr hsoft
  have htv_grad : ∀ w : EuclideanSpace ℝ (Fin n × Fin m),
      ⟪rho1 • grad2DAdj n m b, w - u⟫_ℝ ≤
        EuclideanSpace.l1Norm (grad2D n m w) - EuclideanSpace.l1Norm (grad2D n m u) := by
    intro w
    rw [inner_smul_left, conj_trivial, inner_grad2DAdj_left]
    set ip := ⟪b, grad2D n m (w - u)⟫_ℝ
    set Lw := EuclideanSpace.l1Norm (grad2D n m w)
    set Lu := EuclideanSpace.l1Norm (grad2D n m u)
    set C0 : ℝ := (rho1 / 2) * ‖grad2D n m (w - u)‖ ^ 2
    have hC0 : 0 ≤ C0 := by positivity
    have hstep : ∀ t : ℝ, 0 < t → t < 1 → rho1 * ip ≤ Lw - Lu + t * C0 := by
      intro t ht0 ht1
      let zt := (1 - t) • grad2D n m u + t • grad2D n m w
      have hle := hprox zt
      have h1 : ‖(grad2D n m u + b) - grad2D n m u‖ ^ 2 = ‖b‖ ^ 2 := by
        rw [add_sub_cancel_left]
      have h2 : ‖(grad2D n m u + b) - zt‖ ^ 2 =
          ‖b‖ ^ 2 - 2 * t * ip + t ^ 2 * ‖grad2D n m (w - u)‖ ^ 2 := by
        have hs : (grad2D n m u + b) - zt = b - t • grad2D n m (w - u) := by
          dsimp only [zt]; rw [map_sub, smul_sub, sub_smul, one_smul]; abel
        rw [hs, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
        dsimp only [ip]; ring
      have hl1 : EuclideanSpace.l1Norm zt ≤ (1 - t) * Lu + t * Lw := by
        dsimp only [zt, Lu, Lw]
        calc EuclideanSpace.l1Norm ((1 - t) • grad2D n m u + t • grad2D n m w)
            ≤ EuclideanSpace.l1Norm ((1 - t) • grad2D n m u) +
                EuclideanSpace.l1Norm (t • grad2D n m w) :=
              EuclideanSpace.l1Norm_add_le _ _
          _ = |1 - t| * EuclideanSpace.l1Norm (grad2D n m u) +
                |t| * EuclideanSpace.l1Norm (grad2D n m w) := by
              rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul]
          _ = (1 - t) * EuclideanSpace.l1Norm (grad2D n m u) +
                t * EuclideanSpace.l1Norm (grad2D n m w) := by
              rw [abs_of_pos (sub_pos.mpr ht1), abs_of_pos ht0]
      rw [h1, h2] at hle
      have hscale := mul_le_mul_of_nonneg_left hle hrho1.le
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hrho1.ne', one_mul] at hscale
      have hcomb : t * (rho1 * ip) ≤ t * (Lw - Lu + t * C0) := by
        have hlin : rho1 * (1 / 2) * (‖b‖ ^ 2 - 2 * t * ip + t ^ 2 * ‖grad2D n m (w - u)‖ ^ 2) =
            rho1 * (1 / 2) * ‖b‖ ^ 2 - t * (rho1 * ip) + t * (t * C0) := by
          dsimp only [C0]; ring
        have hlin2 : (1 - t) * Lu + t * Lw = Lu + t * (Lw - Lu) := by ring
        have hlin3 : t * (Lw - Lu + t * C0) = t * (Lw - Lu) + t * (t * C0) := by ring
        linarith only [hscale, hl1, hlin, hlin2, hlin3]
      exact le_of_mul_le_mul_left hcomb ht0
    by_contra hlt
    push Not at hlt
    set eps := rho1 * ip - (Lw - Lu)
    have heps : 0 < eps := sub_pos.mpr hlt
    set t := min (1 / 2 : ℝ) (eps / (2 * C0 + 2))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos heps (by linarith))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbound := hstep t ht0 ht1
    have ht_le : t ≤ eps / (2 * C0 + 2) := min_le_right _ _
    have htC0 : t * C0 < eps := by
      have hmul : t * (2 * C0 + 2) ≤ eps := (le_div_iff₀ (by linarith)).mp ht_le
      nlinarith
    linarith only [hbound, htC0]
  have hlin : l1L2InnerOp A lam rho1 0 rho2 u =
      lam • A.adjoint d + rho1 • grad2DAdj n m (h - b) + rho2 • (v - e) :=
    ((tvInnerEquiv A hlam hrho1.le hrho2).symm_apply_eq.mp hu_eq).symm
  rw [l1L2InnerOp_apply, laplacian2D_apply, hhg, huv, add_zero] at hlin
  have hkkt : lam • A.adjoint (A u - d) + rho1 • grad2DAdj n m b + rho2 • e = 0 := by
    have hsub : (lam • A.adjoint (A u) - rho1 • -grad2DAdj n m (grad2D n m u) + rho2 • u) -
        (lam • A.adjoint d + rho1 • grad2DAdj n m (grad2D n m u - b) + rho2 • (u - e)) = 0 :=
      sub_eq_zero.mpr hlin
    simp only [map_sub, smul_sub, smul_neg, sub_neg_eq_add] at hsub
    have heq : (lam • A.adjoint (A u) + rho1 • grad2DAdj n m (grad2D n m u) + rho2 • u) -
        (lam • A.adjoint d + (rho1 • grad2DAdj n m (grad2D n m u) - rho1 • grad2DAdj n m b) +
          (rho2 • u - rho2 • e)) =
        lam • A.adjoint (A u - d) + rho1 • grad2DAdj n m b + rho2 • e := by
      simp only [map_sub, smul_sub]; abel
    rw [← heq]; exact hsub
  refine ⟨hu_mem, fun w hw ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  rw [tvObj_def, tvObj_def]
  have hA_quad : (lam / 2) * ‖A w - d‖ ^ 2 - (lam / 2) * ‖A u - d‖ ^ 2 =
      lam * ⟪A.adjoint (A u - d), w - u⟫_ℝ + (lam / 2) * ‖A (w - u)‖ ^ 2 := by
    have hsplit : A w - d = (A u - d) + A (w - u) := by rw [map_sub]; abel
    rw [hsplit, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hzero_inner :
      ⟪lam • A.adjoint (A u - d) + rho1 • grad2DAdj n m b + rho2 • e, w - u⟫_ℝ = 0 := by
    rw [hkkt, inner_zero_left]
  simp only [inner_add_left, inner_smul_left, conj_trivial] at hzero_inner
  have hgrad_le := htv_grad w
  rw [inner_smul_left, conj_trivial] at hgrad_le
  have he_le : rho2 * ⟪e, w - u⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrho2.le (he_var w hw)
  have hquad_nn : 0 ≤ (lam / 2) * ‖A (w - u)‖ ^ 2 := by positivity
  linarith [hA_quad]

/-- Limiting-subdifferential stationarity $0 \in \partial \Phi_{TV}(u^*)$ at any fixed point of
`tvAdmmStep` for Algorithm 2. -/
theorem zero_mem_limitingSubdiff_constrainedTVObj_of_tvAdmmStep_eq_self {n m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {α β : ℝ} (hαβ : α ≤ β)
    {lam rho1 rho2 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 < rho1) (hrho2 : 0 < rho2)
    {s : BoxTVState n m}
    (hfp : tvAdmmStep A d α β hlam hrho1.le hrho2 s = s) :
    (0 : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (constrainedTVObj A d lam α β) s.1 := by
  obtain ⟨hu_mem, hmin⟩ :=
    isMinOn_tvObj_of_tvAdmmStep_eq_self A d hαβ hlam hrho1 hrho2 hfp
  have hmin_univ := (isMinOn_tvObj_iff_univ A d lam α β hu_mem).mp hmin
  refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
    (constrainedTVObj_ne_bot A d lam α β s.1) ?_ (hmin_univ.isLocalMin Filter.univ_mem)
  rw [constrainedTVObj_of_mem A d lam α β hu_mem]
  exact EReal.coe_ne_top _

end BoxTVAlgorithm

end Papers.arxiv_2303_08292
