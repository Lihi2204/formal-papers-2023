module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Targeted Mesh Optimization for High-Order Implicit Shock Tracking

This module formalizes under standard Lean axioms the targeted mesh optimization formulation of
the High-Order Implicit Shock Tracking (HOIST) method from Huang, Naudet, and Zahr
(`arXiv:2304.11427v1`) on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin N)`.

## Main declarations

- **Targeted mesh DoF partition**:
  `assembleUnconstrainedDofs`, `assembleMeshDofs`, `constrDofProj`, `unconstrDofProj`,
  `optDofProj`, `smoothDofProj`, `packOptVar`, `packOptPair`, `meshDofEquiv`,
  `norm_assembleMeshDofs_three_sq`, `norm_meshDof_partition_sq`.
- **Boundary-preserving and PDE-smoothed mesh parametrization**:
  `meshParam`, `optDofProj_meshParam`, `meshParam_injective`, `norm_sub_le_norm_meshParam_sub`,
  `constrDofProj_meshParam_mem`, `mapsTo_constrDofProj_meshParam`, `contDiff_meshParam`,
  `pdeSmoothMap`, `pdeMeshParam`, `pdeSmoothMap_residual_eq_zero`, `eq_pdeSmoothMap_iff`,
  `dirichletSmoothEnergy`, `isMinOn_dirichletSmoothEnergy_iff`, `contDiff_pdeSmoothMap`,
  `contDiff_pdeMeshParam`, `contDiff_top_pdeMeshParam_affine`.
- **HOIST objective and nonlinear least-squares structure**:
  `hoistErrObj`, `hoistMshObj`, `hoistObj`, `hoistObj_nonneg`, `hoistObj_mono_abs_kappa`,
  `hoistObj_eq_zero_iff`, `hasFDerivAt_hoistObj_param`, `differentiableAt_hoistObj_param`,
  `hoistCombinedResidual`, `half_norm_sq_hoistCombinedResidual`, `hasGradientAt_hoistObj_packed`.
- **Levenberg–Marquardt Hessian, PDE-constrained optimality, and SQP $\ell_1$ merit descent**:
  `hoistLMMatrix_posDef`, `hoistLMMatrix_posDef_benchmarks`, `hoistFeasibleSet`,
  `IsHoistGlobalMin`, `IsHoistLocalMin`, `IsHoistGlobalMin.isHoistLocalMin`,
  `isHoistGlobalMin_of_zero_residuals`, `sqpStep`, `sqpTrajectory`, `sqpTrajectory_eq_add_sum`,
  `l1NormVec`, `l1Merit`, `sqp_l1Merit_directional_descent_le`,
  `sqp_l1Merit_directional_descent_neg`, `exists_sqpStep_l1Merit_lt`.

## Source correspondence

- `arXiv:2304.11427v1`, `opt_form.tex`:
  - : `assembleUnconstrainedDofs`, `assembleMeshDofs`, `constrDofProj`,
    `unconstrDofProj`, `optDofProj`, `smoothDofProj`, `meshDofEquiv`,
    `norm_assembleMeshDofs_three_sq`, `norm_meshDof_partition_sq`.
  - : `meshParam`, `optDofProj_meshParam`, `meshParam_injective`,
    `norm_sub_le_norm_meshParam_sub`, `constrDofProj_meshParam_mem`,
    `mapsTo_constrDofProj_meshParam`, `contDiff_meshParam`, `pdeSmoothMap`, `pdeMeshParam`,
    `pdeSmoothMap_residual_eq_zero`, `eq_pdeSmoothMap_iff`, `dirichletSmoothEnergy`,
    `isMinOn_dirichletSmoothEnergy_iff`, `contDiff_pdeSmoothMap`, `contDiff_pdeMeshParam`.
  -  and : `hoistErrObj`, `hoistMshObj`, `hoistObj`,
    `hoistObj_eq_zero_iff`, `hasFDerivAt_hoistObj_param`, `hoistCombinedResidual`,
    `hasGradientAt_hoistObj_packed`, `hoistFeasibleSet`, `IsHoistGlobalMin`, `IsHoistLocalMin`,
    `isHoistGlobalMin_of_zero_residuals`.
  - : `packOptVar`, `packOptPair`, `hoistLMMatrix_posDef`, `sqpStep`,
    `sqpTrajectory`, `sqpTrajectory_eq_add_sum`, `l1NormVec`, `l1Merit`,
    `sqp_l1Merit_directional_descent_le`, `sqp_l1Merit_directional_descent_neg`,
    `exists_sqpStep_l1Merit_lt`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2304_11427

/-! ### 1. Targeted Mesh DoF Partition and PDE-Smoothed Boundary-Preserving Parametrization -/

/-- Block concatenation of optimized DoFs `y` and smoothed interior DoFs `xs` into the
unconstrained mesh DoF vector `(y, xs)` in `EuclideanSpace ℝ (Fin (Ny + Ns))`. -/
def assembleUnconstrainedDofs {Ny Ns : ℕ}
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    EuclideanSpace ℝ (Fin (Ny + Ns)) :=
  WithLp.toLp 2 (Fin.addCases y.ofLp xs.ofLp)

lemma assembleUnconstrainedDofs_def {Ny Ns : ℕ}
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    assembleUnconstrainedDofs y xs = WithLp.toLp 2 (Fin.addCases y.ofLp xs.ofLp) := by rfl

@[simp, grind =]
lemma assembleUnconstrainedDofs_castAdd {Ny Ns : ℕ}
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) (i : Fin Ny) :
    assembleUnconstrainedDofs y xs (Fin.castAdd Ns i) = y i := by simp [assembleUnconstrainedDofs]

@[simp, grind =]
lemma assembleUnconstrainedDofs_natAdd {Ny Ns : ℕ}
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) (j : Fin Ns) :
    assembleUnconstrainedDofs y xs (Fin.natAdd Ny j) = xs j := by simp [assembleUnconstrainedDofs]

@[simp, grind =]
lemma assembleUnconstrainedDofs_zero {Ny Ns : ℕ} :
    assembleUnconstrainedDofs (0 : EuclideanSpace ℝ (Fin Ny)) (0 : EuclideanSpace ℝ (Fin Ns)) =
      0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Block concatenation of constrained boundary DoFs `xc` and unconstrained DoFs `xu` into the
full mesh DoF vector `(xc, xu)` in `EuclideanSpace ℝ (Fin (Nc + Nu))`. -/
def assembleMeshDofs {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) :
    EuclideanSpace ℝ (Fin (Nc + Nu)) :=
  WithLp.toLp 2 (Fin.addCases xc.ofLp xu.ofLp)

lemma assembleMeshDofs_def {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) :
    assembleMeshDofs xc xu = WithLp.toLp 2 (Fin.addCases xc.ofLp xu.ofLp) := by rfl

@[simp, grind =]
lemma assembleMeshDofs_castAdd {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) (i : Fin Nc) :
    assembleMeshDofs xc xu (Fin.castAdd Nu i) = xc i := by simp [assembleMeshDofs]

@[simp, grind =]
lemma assembleMeshDofs_natAdd {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) (j : Fin Nu) :
    assembleMeshDofs xc xu (Fin.natAdd Nc j) = xu j := by simp [assembleMeshDofs]

@[simp, grind =]
lemma assembleMeshDofs_zero {Nc Nu : ℕ} :
    assembleMeshDofs (0 : EuclideanSpace ℝ (Fin Nc)) (0 : EuclideanSpace ℝ (Fin Nu)) = 0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp, grind =]
lemma assembleMeshDofs_add {Nc Nu : ℕ}
    (xc₁ xc₂ : EuclideanSpace ℝ (Fin Nc)) (xu₁ xu₂ : EuclideanSpace ℝ (Fin Nu)) :
    assembleMeshDofs (xc₁ + xc₂) (xu₁ + xu₂) =
      assembleMeshDofs xc₁ xu₁ + assembleMeshDofs xc₂ xu₂ := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp, grind =]
lemma assembleMeshDofs_smul {Nc Nu : ℕ} (c : ℝ)
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) :
    assembleMeshDofs (c • xc) (c • xu) = c • assembleMeshDofs xc xu := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Orthogonal coordinate projection onto the constrained mesh DoF block `xc`. -/
def constrDofProj {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) : EuclideanSpace ℝ (Fin Nc) :=
  WithLp.toLp 2 (fun i ↦ x (Fin.castAdd Nu i))

lemma constrDofProj_def {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) :
    constrDofProj x = WithLp.toLp 2 (fun i ↦ x (Fin.castAdd Nu i)) := by rfl

@[simp, grind =]
lemma constrDofProj_apply {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) (i : Fin Nc) :
    constrDofProj x i = x (Fin.castAdd Nu i) := by rfl

@[simp, grind =]
theorem constrDofProj_assembleMeshDofs {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) :
    constrDofProj (assembleMeshDofs xc xu) = xc := by ext i; simp

/-- Orthogonal coordinate projection onto the unconstrained mesh DoF block `xu`. -/
def unconstrDofProj {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) :
    EuclideanSpace ℝ (Fin Nu) :=
  WithLp.toLp 2 (fun j ↦ x (Fin.natAdd Nc j))

lemma unconstrDofProj_def {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) :
    unconstrDofProj x = WithLp.toLp 2 (fun j ↦ x (Fin.natAdd Nc j)) := by rfl

@[simp, grind =]
lemma unconstrDofProj_apply {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) (j : Fin Nu) :
    unconstrDofProj x j = x (Fin.natAdd Nc j) := by rfl

@[simp, grind =]
theorem unconstrDofProj_assembleMeshDofs {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) :
    unconstrDofProj (assembleMeshDofs xc xu) = xu := by ext j; simp

/-- Exact reconstruction of a mesh vector from its constrained and unconstrained blocks. -/
@[simp, grind =]
theorem assembleMeshDofs_proj {Nc Nu : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + Nu))) :
    assembleMeshDofs (constrDofProj x) (unconstrDofProj x) = x := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Orthogonal coordinate projection onto the optimized shock-tracking mesh DoFs `y`. -/
def optDofProj {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) :
    EuclideanSpace ℝ (Fin Ny) :=
  constrDofProj (unconstrDofProj x)

lemma optDofProj_def {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) :
    optDofProj x = constrDofProj (unconstrDofProj x) := by rfl

@[simp, grind =]
lemma optDofProj_apply {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) (i : Fin Ny) :
    optDofProj x i = x (Fin.natAdd Nc (Fin.castAdd Ns i)) := by rfl

@[simp, grind =]
theorem optDofProj_assembleMeshDofs {Nc Ny Ns : ℕ} (xc : EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    optDofProj (assembleMeshDofs xc (assembleUnconstrainedDofs y xs)) = y := by ext i; simp

/-- Orthogonal coordinate projection onto the PDE-smoothed interior mesh DoFs `xs`. -/
def smoothDofProj {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) :
    EuclideanSpace ℝ (Fin Ns) :=
  unconstrDofProj (unconstrDofProj x)

lemma smoothDofProj_def {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) :
    smoothDofProj x = unconstrDofProj (unconstrDofProj x) := by rfl

@[simp, grind =]
lemma smoothDofProj_apply {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns))))
    (j : Fin Ns) :
    smoothDofProj x j = x (Fin.natAdd Nc (Fin.natAdd Ny j)) := by rfl

@[simp, grind =]
theorem smoothDofProj_assembleMeshDofs {Nc Ny Ns : ℕ} (xc : EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    smoothDofProj (assembleMeshDofs xc (assembleUnconstrainedDofs y xs)) = xs := by ext j; simp

/-- Exact three-block reconstruction `x = (xc, (y, xs))` from `constrDofProj`, `optDofProj`, and
`smoothDofProj`. -/
@[simp, grind =]
theorem assembleMeshDofs_three_proj {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) :
    assembleMeshDofs (constrDofProj x)
      (assembleUnconstrainedDofs (optDofProj x) (smoothDofProj x)) = x := by
  have hun : assembleUnconstrainedDofs (optDofProj x) (smoothDofProj x) = unconstrDofProj x :=
    assembleMeshDofs_proj (unconstrDofProj x)
  rw [hun, assembleMeshDofs_proj]

/-- Euclidean norm-square additivity across the two-block mesh DoF assembly. -/
@[simp, grind =]
theorem norm_assembleMeshDofs_sq {Nc Nu : ℕ}
    (xc : EuclideanSpace ℝ (Fin Nc)) (xu : EuclideanSpace ℝ (Fin Nu)) :
    ‖assembleMeshDofs xc xu‖ ^ 2 = ‖xc‖ ^ 2 + ‖xu‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp

/-- Euclidean norm-square additivity across the unconstrained DoF assembly `(y, xs)`. -/
@[simp, grind =]
theorem norm_assembleUnconstrainedDofs_sq {Ny Ns : ℕ}
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    ‖assembleUnconstrainedDofs y xs‖ ^ 2 = ‖y‖ ^ 2 + ‖xs‖ ^ 2 :=
  norm_assembleMeshDofs_sq y xs

/-- Three-block Pythagorean identity for the targeted HOIST mesh DoF partition
`‖(xc, (y, xs))‖ ^ 2 = ‖xc‖ ^ 2 + ‖y‖ ^ 2 + ‖xs‖ ^ 2`. -/
@[grind =]
theorem norm_assembleMeshDofs_three_sq {Nc Ny Ns : ℕ} (xc : EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    ‖assembleMeshDofs xc (assembleUnconstrainedDofs y xs)‖ ^ 2 =
      ‖xc‖ ^ 2 + ‖y‖ ^ 2 + ‖xs‖ ^ 2 := by
  rw [norm_assembleMeshDofs_sq, norm_assembleUnconstrainedDofs_sq, add_assoc]

/-- Norm-square decomposition of any mesh vector `x` into constrained, optimized, and smoothed
components. -/
theorem norm_meshDof_partition_sq {Nc Ny Ns : ℕ} (x : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))) :
    ‖x‖ ^ 2 = ‖constrDofProj x‖ ^ 2 + ‖optDofProj x‖ ^ 2 + ‖smoothDofProj x‖ ^ 2 := by
  conv_lhs => rw [← assembleMeshDofs_three_proj x]
  exact norm_assembleMeshDofs_three_sq _ _ _

/-- Linear isometric equivalence packing an `L²` product of Euclidean spaces `(u, y)` into a
combined Euclidean vector in `EuclideanSpace ℝ (Fin (Nu + Ny))`. -/
noncomputable def packOptVar {Nu Ny : ℕ} :
    WithLp 2 (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Nu + Ny)) where
  toFun z := assembleMeshDofs z.fst z.snd
  map_add' z₁ z₂ := by exact assembleMeshDofs_add z₁.fst z₂.fst z₁.snd z₂.snd
  map_smul' c z := by exact assembleMeshDofs_smul c z.fst z.snd
  invFun w := WithLp.toLp 2 (constrDofProj w, unconstrDofProj w)
  left_inv z := by rcases z with ⟨⟨u, y⟩⟩; simp
  right_inv w := by exact assembleMeshDofs_proj w
  norm_map' z := by
    change ‖assembleMeshDofs z.fst z.snd‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_assembleMeshDofs_sq,
      WithLp.prod_norm_sq_eq_of_L2]

@[simp, grind =]
lemma packOptVar_apply {Nu Ny : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny))) :
    packOptVar z = assembleMeshDofs z.fst z.snd := by rfl

@[simp, grind =]
lemma packOptVar_symm_fst {Nu Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Nu + Ny))) :
    (packOptVar.symm w).fst = constrDofProj w := by rfl

@[simp, grind =]
lemma packOptVar_symm_snd {Nu Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Nu + Ny))) :
    (packOptVar.symm w).snd = unconstrDofProj w := by rfl

/-- Continuous linear equivalence between the bare product
`EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)` and `EuclideanSpace ℝ (Fin (Nu + Ny))`. -/
noncomputable def packOptPair {Nu Ny : ℕ} :
    (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Nu + Ny)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin Nu)) (EuclideanSpace ℝ (Fin Ny))).symm.trans
    packOptVar.toContinuousLinearEquiv

@[simp, grind =]
lemma packOptPair_apply {Nu Ny : ℕ} (z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    packOptPair z = assembleMeshDofs z.1 z.2 := by rfl

@[simp, grind =]
lemma packOptPair_symm_apply {Nu Ny : ℕ} (w : EuclideanSpace ℝ (Fin (Nu + Ny))) :
    packOptPair.symm w = (constrDofProj w, unconstrDofProj w) := by rfl

/-- Norm-square identity for `packOptPair (u, y)`. -/
@[grind =]
theorem norm_packOptPair_sq {Nu Ny : ℕ}
    (u : EuclideanSpace ℝ (Fin Nu)) (y : EuclideanSpace ℝ (Fin Ny)) :
    ‖packOptPair (u, y)‖ ^ 2 = ‖u‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [packOptPair_apply]
  exact norm_assembleMeshDofs_sq u y

/-- Linear isometric equivalence representing the nested two-level mesh DoF partition
`(xc, (y, xs))` on `EuclideanSpace ℝ (Fin (Nc + (Ny + Ns)))`. -/
noncomputable def meshDofEquiv {Nc Ny Ns : ℕ} :
    WithLp 2 (EuclideanSpace ℝ (Fin Nc) ×
      WithLp 2 (EuclideanSpace ℝ (Fin Ny) × EuclideanSpace ℝ (Fin Ns))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Nc + (Ny + Ns))) where
  toFun p := assembleMeshDofs p.fst (assembleUnconstrainedDofs p.snd.fst p.snd.snd)
  map_add' p₁ p₂ := by
    have hun : assembleUnconstrainedDofs (p₁ + p₂).snd.fst (p₁ + p₂).snd.snd =
        assembleUnconstrainedDofs p₁.snd.fst p₁.snd.snd +
          assembleUnconstrainedDofs p₂.snd.fst p₂.snd.snd := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    rw [hun]
    exact assembleMeshDofs_add _ _ _ _
  map_smul' c p := by
    have hun : assembleUnconstrainedDofs (c • p).snd.fst (c • p).snd.snd =
        c • assembleUnconstrainedDofs p.snd.fst p.snd.snd := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    rw [RingHom.id_apply, hun]
    exact assembleMeshDofs_smul c _ _
  invFun x := WithLp.toLp 2 (constrDofProj x, WithLp.toLp 2 (optDofProj x, smoothDofProj x))
  left_inv p := by rcases p with ⟨⟨xc, ⟨⟨y, xs⟩⟩⟩⟩; simp
  right_inv x := by exact assembleMeshDofs_three_proj x
  norm_map' p := by
    change ‖assembleMeshDofs p.fst (assembleUnconstrainedDofs p.snd.fst p.snd.snd)‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_assembleMeshDofs_three_sq,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_assoc]

@[simp, grind =]
lemma meshDofEquiv_apply {Nc Ny Ns : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin Nc) ×
      WithLp 2 (EuclideanSpace ℝ (Fin Ny) × EuclideanSpace ℝ (Fin Ns)))) :
    meshDofEquiv p =
      assembleMeshDofs p.fst (assembleUnconstrainedDofs p.snd.fst p.snd.snd) := by rfl

private noncomputable def inlBlockCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  (packOptPair (Nu := m) (Ny := n)).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))

private noncomputable def inrBlockCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  (packOptPair (Nu := m) (Ny := n)).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))

private lemma assembleMeshDofs_eq_inl_add_inr {m n : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    assembleMeshDofs v w = inlBlockCLM m n v + inrBlockCLM m n w := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [inlBlockCLM, inrBlockCLM]

/-- Targeted HOIST mesh DoF parametrization mapping optimized DoFs `y` to the full mesh coordinate
vector `(cMap y, (y, sMap y))`. -/
def meshParam {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y : EuclideanSpace ℝ (Fin Ny)) : EuclideanSpace ℝ (Fin (Nc + (Ny + Ns))) :=
  assembleMeshDofs (cMap y) (assembleUnconstrainedDofs y (sMap y))

lemma meshParam_def {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    meshParam cMap sMap y =
      assembleMeshDofs (cMap y) (assembleUnconstrainedDofs y (sMap y)) := by rfl

/-- Free-motion property of the optimized mesh DoFs: `optDofProj` is a left inverse to `meshParam`
for arbitrary boundary-sliding and interior-smoothing maps `cMap` and `sMap`. -/
@[simp, grind =]
theorem optDofProj_meshParam {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y : EuclideanSpace ℝ (Fin Ny)) : optDofProj (meshParam cMap sMap y) = y := by
  rw [meshParam_def]; exact optDofProj_assembleMeshDofs (cMap y) y (sMap y)

@[simp, grind =]
theorem constrDofProj_meshParam {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y : EuclideanSpace ℝ (Fin Ny)) : constrDofProj (meshParam cMap sMap y) = cMap y := by
  rw [meshParam_def]; exact constrDofProj_assembleMeshDofs (cMap y) _

@[simp, grind =]
theorem smoothDofProj_meshParam {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y : EuclideanSpace ℝ (Fin Ny)) : smoothDofProj (meshParam cMap sMap y) = sMap y := by
  rw [meshParam_def]; exact smoothDofProj_assembleMeshDofs (cMap y) y (sMap y)

/-- Universal injectivity of `meshParam cMap sMap` for any `cMap` and `sMap`. -/
theorem meshParam_injective {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns)) :
    Function.Injective (meshParam cMap sMap) := by
  intro y₁ y₂ h
  simpa only [optDofProj_meshParam] using congrArg optDofProj h

/-- Quantitative lower bound `‖y₁ - y₂‖ ≤ ‖meshParam cMap sMap y₁ - meshParam cMap sMap y₂‖`
witnessing non-collapsing free motion of optimized DoFs. -/
theorem norm_sub_le_norm_meshParam_sub {Nc Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y₁ y₂ : EuclideanSpace ℝ (Fin Ny)) :
    ‖y₁ - y₂‖ ≤ ‖meshParam cMap sMap y₁ - meshParam cMap sMap y₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff : optDofProj (meshParam cMap sMap y₁ - meshParam cMap sMap y₂) = y₁ - y₂ := by
    ext i; simp [meshParam]
  rw [norm_meshDof_partition_sq (meshParam cMap sMap y₁ - meshParam cMap sMap y₂), hdiff]
  nlinarith [sq_nonneg ‖constrDofProj (meshParam cMap sMap y₁ - meshParam cMap sMap y₂)‖,
    sq_nonneg ‖smoothDofProj (meshParam cMap sMap y₁ - meshParam cMap sMap y₂)‖]

/-- Boundary-preservation property: whenever `cMap y` lies in the boundary manifold/locus
`B_constr`, the constrained block of `meshParam cMap sMap y` stays in `B_constr`. -/
theorem constrDofProj_meshParam_mem {Nc Ny Ns : ℕ}
    {cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)}
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    {B_constr : Set (EuclideanSpace ℝ (Fin Nc))} {y : EuclideanSpace ℝ (Fin Ny)}
    (hc : cMap y ∈ B_constr) : constrDofProj (meshParam cMap sMap y) ∈ B_constr := by
  rwa [constrDofProj_meshParam]

/-- Global boundary-sliding invariance of `meshParam` across all optimized DoF configurations. -/
theorem mapsTo_constrDofProj_meshParam {Nc Ny Ns : ℕ}
    {cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)}
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    {B_constr : Set (EuclideanSpace ℝ (Fin Nc))}
    (hc : ∀ y, cMap y ∈ B_constr) (y : EuclideanSpace ℝ (Fin Ny)) :
    constrDofProj (meshParam cMap sMap y) ∈ B_constr :=
  constrDofProj_meshParam_mem sMap (hc y)

/-- Smoothness of `meshParam cMap sMap` inherited from `cMap` and `sMap`. -/
theorem contDiff_meshParam {Nc Ny Ns : ℕ} {k : WithTop ℕ∞}
    {cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)}
    {sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns)}
    (hc : ContDiff ℝ k cMap) (hs : ContDiff ℝ k sMap) :
    ContDiff ℝ k (meshParam cMap sMap) := by
  have hun : ContDiff ℝ k (fun y ↦ assembleUnconstrainedDofs y (sMap y)) := by
    have heq : (fun y ↦ assembleUnconstrainedDofs y (sMap y)) =
        fun y ↦ inlBlockCLM Ny Ns y + inrBlockCLM Ny Ns (sMap y) :=
      funext fun y ↦ assembleMeshDofs_eq_inl_add_inr y (sMap y)
    rw [heq]
    exact (inlBlockCLM Ny Ns).contDiff.add ((inrBlockCLM Ny Ns).contDiff.comp hs)
  have heq2 : meshParam cMap sMap =
      fun y ↦ inlBlockCLM Nc (Ny + Ns) (cMap y) +
        inrBlockCLM Nc (Ny + Ns) (assembleUnconstrainedDofs y (sMap y)) :=
    funext fun y ↦ assembleMeshDofs_eq_inl_add_inr (cMap y) _
  rw [heq2]
  exact ((inlBlockCLM Nc (Ny + Ns)).contDiff.comp hc).add
    ((inrBlockCLM Nc (Ny + Ns)).contDiff.comp hun)

/-- Secondary-shock specialization (`Ns = 0`): all unconstrained mesh DoFs are optimized, so the
smoothed interior block is identically zero. -/
@[simp, grind =]
theorem smoothDofProj_eq_zero_of_ns_zero {Nc Ny : ℕ}
    (x : EuclideanSpace ℝ (Fin (Nc + (Ny + 0)))) : smoothDofProj x = 0 := by
  ext j; exact Fin.elim0 j

/-- Secondary-shock specialization (`Ns = 0`): the unconstrained DoF norm equals the optimized DoF
norm `‖y‖`. -/
@[simp, grind =]
theorem norm_unconstrDofProj_meshParam_ns_zero {Nc Ny : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin 0))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    ‖unconstrDofProj (meshParam cMap sMap y)‖ = ‖y‖ := by
  have hs0 : sMap y = 0 := by ext j; exact Fin.elim0 j
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), meshParam_def, unconstrDofProj_assembleMeshDofs,
    norm_assembleUnconstrainedDofs_sq, hs0]
  simp

/-- Pure shock-boundary / unconstrained mesh specialization (`Nc = 0`): the full mesh norm-square
splits into optimized and smoothed contributions `‖y‖ ^ 2 + ‖sMap y‖ ^ 2`. -/
@[simp, grind =]
theorem norm_meshParam_nc_zero_sq {Ny Ns : ℕ}
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin 0))
    (sMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Ns))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    ‖meshParam cMap sMap y‖ ^ 2 = ‖y‖ ^ 2 + ‖sMap y‖ ^ 2 := by
  have hc0 : cMap y = 0 := by ext i; exact Fin.elim0 i
  rw [meshParam_def, norm_assembleMeshDofs_three_sq, hc0]
  simp

/-- Concrete Dirichlet PDE-based interior smoothing map solving the block stiffness equilibrium
`Kss.mulVec xs + Ksy.mulVec y + Ksc.mulVec (cMap y) = 0`. -/
noncomputable def pdeSmoothMap {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) : EuclideanSpace ℝ (Fin Ns) :=
  WithLp.toLp 2 (-Kss⁻¹ *ᵥ (Ksy *ᵥ y + Ksc *ᵥ cMap y))

lemma pdeSmoothMap_def {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    pdeSmoothMap Kss Ksy Ksc cMap y =
      WithLp.toLp 2 (-Kss⁻¹ *ᵥ (Ksy *ᵥ y + Ksc *ᵥ cMap y)) := by rfl

/-- Full boundary-preserving and PDE-smoothed mesh parametrization combining `cMap` with
`pdeSmoothMap`. -/
noncomputable def pdeMeshParam {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)) :
    EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin (Nc + (Ny + Ns))) :=
  meshParam cMap (pdeSmoothMap Kss Ksy Ksc cMap)

lemma pdeMeshParam_def {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)) :
    pdeMeshParam Kss Ksy Ksc cMap = meshParam cMap (pdeSmoothMap Kss Ksy Ksc cMap) := by rfl

@[simp, grind =]
theorem optDofProj_pdeMeshParam {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) : optDofProj (pdeMeshParam Kss Ksy Ksc cMap y) = y := by
  rw [pdeMeshParam_def, optDofProj_meshParam]

@[simp, grind =]
theorem constrDofProj_pdeMeshParam {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) : constrDofProj (pdeMeshParam Kss Ksy Ksc cMap y) = cMap y := by
  rw [pdeMeshParam_def, constrDofProj_meshParam]

@[simp, grind =]
theorem smoothDofProj_pdeMeshParam {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    smoothDofProj (pdeMeshParam Kss Ksy Ksc cMap y) = pdeSmoothMap Kss Ksy Ksc cMap y := by
  rw [pdeMeshParam_def, smoothDofProj_meshParam]

/-- Injectivity of `pdeMeshParam Kss Ksy Ksc cMap`. -/
theorem pdeMeshParam_injective {Nc Ny Ns : ℕ} (Kss : Matrix (Fin Ns) (Fin Ns) ℝ)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)) :
    Function.Injective (pdeMeshParam Kss Ksy Ksc cMap) := by
  rw [pdeMeshParam_def]; exact meshParam_injective cMap _

/-- Exact vanishing of the Dirichlet linear elasticity / Laplacian interior block residual for
`pdeSmoothMap` whenever `IsUnit Kss.det`. -/
theorem pdeSmoothMap_residual_eq_zero_of_isUnit_det {Nc Ny Ns : ℕ}
    {Kss : Matrix (Fin Ns) (Fin Ns) ℝ} (hdet : IsUnit Kss.det)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    Kss.mulVec (pdeSmoothMap Kss Ksy Ksc cMap y) + Ksy.mulVec y + Ksc.mulVec (cMap y) = 0 := by
  have hmul : Kss *ᵥ (-Kss⁻¹ *ᵥ (Ksy *ᵥ y + Ksc *ᵥ cMap y)) = -(Ksy *ᵥ y + Ksc *ᵥ cMap y) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Kss hdet, Matrix.one_mulVec]
  change Kss *ᵥ (-Kss⁻¹ *ᵥ (Ksy *ᵥ y + Ksc *ᵥ cMap y)) + Ksy *ᵥ y + Ksc *ᵥ cMap y = 0
  rw [hmul]; abel

/-- Exact vanishing of the Dirichlet interior stiffness residual when `Kss` is symmetric positive
definite (`Kss.PosDef`). -/
theorem pdeSmoothMap_residual_eq_zero {Nc Ny Ns : ℕ}
    {Kss : Matrix (Fin Ns) (Fin Ns) ℝ} (hKss : Kss.PosDef)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) :
    Kss.mulVec (pdeSmoothMap Kss Ksy Ksc cMap y) + Ksy.mulVec y + Ksc.mulVec (cMap y) = 0 :=
  pdeSmoothMap_residual_eq_zero_of_isUnit_det
    ((Matrix.isUnit_iff_isUnit_det Kss).mp hKss.isUnit) Ksy Ksc cMap y

/-- Uniqueness characterization of `pdeSmoothMap` as the unique interior displacement vector `xs`
satisfying the Dirichlet equilibrium equation under `IsUnit Kss.det`. -/
theorem eq_pdeSmoothMap_iff_of_isUnit_det {Nc Ny Ns : ℕ}
    {Kss : Matrix (Fin Ns) (Fin Ns) ℝ} (hdet : IsUnit Kss.det)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    Kss.mulVec xs + Ksy.mulVec y + Ksc.mulVec (cMap y) = 0 ↔
      xs = pdeSmoothMap Kss Ksy Ksc cMap y := by
  refine ⟨fun hres ↦ ?_, fun hxs ↦ hxs ▸
    pdeSmoothMap_residual_eq_zero_of_isUnit_det hdet Ksy Ksc cMap y⟩
  have heq : Kss *ᵥ xs = -(Ksy *ᵥ y + Ksc *ᵥ cMap y) := by
    rw [add_assoc] at hres
    exact eq_neg_of_add_eq_zero_left hres
  have hinv : (xs : Fin Ns → ℝ) = -Kss⁻¹ *ᵥ (Ksy *ᵥ y + Ksc *ᵥ cMap y) := by
    rw [← Matrix.one_mulVec xs, ← Matrix.nonsing_inv_mul Kss hdet, ← Matrix.mulVec_mulVec,
      heq, Matrix.neg_mulVec, Matrix.mulVec_neg]
  ext j; exact congrFun hinv j

/-- Uniqueness characterization of `pdeSmoothMap` under `Kss.PosDef`. -/
theorem eq_pdeSmoothMap_iff {Nc Ny Ns : ℕ}
    {Kss : Matrix (Fin Ns) (Fin Ns) ℝ} (hKss : Kss.PosDef)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    Kss.mulVec xs + Ksy.mulVec y + Ksc.mulVec (cMap y) = 0 ↔
      xs = pdeSmoothMap Kss Ksy Ksc cMap y :=
  eq_pdeSmoothMap_iff_of_isUnit_det
    ((Matrix.isUnit_iff_isUnit_det Kss).mp hKss.isUnit) Ksy Ksc cMap y xs

/-- Discrete Dirichlet interior strain energy functional for PDE-based mesh smoothing at boundary
displacements `(cMap y, y)`. -/
noncomputable def dirichletSmoothEnergy {Nc Ny Ns : ℕ}
    (Kss : Matrix (Fin Ns) (Fin Ns) ℝ) (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ)
    (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct xs.ofLp (Kss.mulVec xs.ofLp) +
    dotProduct xs.ofLp (Ksy.mulVec y.ofLp + Ksc.mulVec (cMap y).ofLp)

lemma dirichletSmoothEnergy_def {Nc Ny Ns : ℕ}
    (Kss : Matrix (Fin Ns) (Fin Ns) ℝ) (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ)
    (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    dirichletSmoothEnergy Kss Ksy Ksc cMap y xs =
      (1 / 2 : ℝ) * dotProduct xs.ofLp (Kss.mulVec xs.ofLp) +
        dotProduct xs.ofLp (Ksy.mulVec y.ofLp + Ksc.mulVec (cMap y).ofLp) := by rfl

/-- Variational characterization: when `Kss.PosDef`, `pdeSmoothMap Kss Ksy Ksc cMap y` is the
unique global minimizer of `dirichletSmoothEnergy Kss Ksy Ksc cMap y`. -/
theorem isMinOn_dirichletSmoothEnergy_iff {Nc Ny Ns : ℕ}
    {Kss : Matrix (Fin Ns) (Fin Ns) ℝ} (hKss : Kss.PosDef)
    (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ) (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    (cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc))
    (y : EuclideanSpace ℝ (Fin Ny)) (xs : EuclideanSpace ℝ (Fin Ns)) :
    IsMinOn (dirichletSmoothEnergy Kss Ksy Ksc cMap y) univ xs ↔
      xs = pdeSmoothMap Kss Ksy Ksc cMap y := by
  let xsStar := pdeSmoothMap Kss Ksy Ksc cMap y
  let rhs : Fin Ns → ℝ := Ksy.mulVec y.ofLp + Ksc.mulVec (cMap y).ofLp
  have hstat : Kss *ᵥ xsStar.ofLp + rhs = 0 := by
    simpa only [rhs, add_assoc] using pdeSmoothMap_residual_eq_zero hKss Ksy Ksc cMap y
  have hsymm : ∀ u v : Fin Ns → ℝ, dotProduct u (Kss *ᵥ v) = dotProduct v (Kss *ᵥ u) := by
    intro u v
    have hT : Kssᵀ = Kss := Matrix.isHermitian_iff_isSymm.mp hKss.1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have hexcess : ∀ w : EuclideanSpace ℝ (Fin Ns),
      dirichletSmoothEnergy Kss Ksy Ksc cMap y w -
        dirichletSmoothEnergy Kss Ksy Ksc cMap y xsStar =
      (1 / 2 : ℝ) * dotProduct (w - xsStar).ofLp (Kss *ᵥ (w - xsStar).ofLp) := by
    intro w
    let d : Fin Ns → ℝ := (w - xsStar).ofLp
    have hw : w.ofLp = xsStar.ofLp + d := by simp [d]
    have hKss_eq : Kss *ᵥ xsStar.ofLp = -rhs := eq_neg_of_add_eq_zero_left hstat
    change (1 / 2 : ℝ) * dotProduct w.ofLp (Kss *ᵥ w.ofLp) + dotProduct w.ofLp rhs -
        ((1 / 2 : ℝ) * dotProduct xsStar.ofLp (Kss *ᵥ xsStar.ofLp) +
          dotProduct xsStar.ofLp rhs) =
      (1 / 2 : ℝ) * dotProduct d (Kss *ᵥ d)
    rw [hw, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
      hsymm xsStar.ofLp d, hKss_eq]
    simp only [dotProduct_neg]
    ring
  refine ⟨fun hmin ↦ ?_, fun hxs w _ ↦ ?_⟩
  · by_contra hne
    have hd_ne : (xs - xsStar).ofLp ≠ 0 := fun h0 ↦
      hne (by ext j; exact sub_eq_zero.mp (congrFun h0 j))
    have hpos : 0 < dotProduct (xs - xsStar).ofLp (Kss *ᵥ (xs - xsStar).ofLp) := by
      simpa only [star_trivial] using hKss.dotProduct_mulVec_pos hd_ne
    have hle := hmin (mem_univ xsStar)
    have hex := hexcess xs
    change dirichletSmoothEnergy Kss Ksy Ksc cMap y xs ≤
      dirichletSmoothEnergy Kss Ksy Ksc cMap y xsStar at hle
    linarith
  · rw [hxs]
    have hnn : 0 ≤ dotProduct (w - xsStar).ofLp (Kss *ᵥ (w - xsStar).ofLp) := by
      simpa only [star_trivial] using
        hKss.posSemidef.dotProduct_mulVec_nonneg (w - xsStar).ofLp
    have hex := hexcess w
    change dirichletSmoothEnergy Kss Ksy Ksc cMap y xsStar ≤
      dirichletSmoothEnergy Kss Ksy Ksc cMap y w
    linarith

/-- Smoothness (`ContDiff ℝ k`) of `pdeSmoothMap` whenever `cMap` is `C^k`. -/
theorem contDiff_pdeSmoothMap {Nc Ny Ns : ℕ} {k : WithTop ℕ∞}
    (Kss : Matrix (Fin Ns) (Fin Ns) ℝ) (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ)
    (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    {cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)}
    (hc : ContDiff ℝ k cMap) :
    ContDiff ℝ k (pdeSmoothMap Kss Ksy Ksc cMap) := by
  let Linv := (Matrix.toEuclideanLin (-Kss⁻¹)).toContinuousLinearMap
  let Lsy := (Matrix.toEuclideanLin Ksy).toContinuousLinearMap
  let Lsc := (Matrix.toEuclideanLin Ksc).toContinuousLinearMap
  have heq : pdeSmoothMap Kss Ksy Ksc cMap = fun y ↦ Linv (Lsy y + Lsc (cMap y)) := by
    ext y j
    simp [pdeSmoothMap, Linv, Lsy, Lsc, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_add]
    simp only [Matrix.neg_mulVec, Pi.neg_apply]
    ring
  rw [heq]
  exact Linv.contDiff.comp (Lsy.contDiff.add (Lsc.contDiff.comp hc))

/-- Smoothness (`ContDiff ℝ k`, including `k = ⊤`) of the full PDE-smoothed mesh parametrization
`pdeMeshParam` whenever `cMap` is `C^k`. -/
theorem contDiff_pdeMeshParam {Nc Ny Ns : ℕ} {k : WithTop ℕ∞}
    (Kss : Matrix (Fin Ns) (Fin Ns) ℝ) (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ)
    (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ)
    {cMap : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nc)}
    (hc : ContDiff ℝ k cMap) :
    ContDiff ℝ k (pdeMeshParam Kss Ksy Ksc cMap) := by
  rw [pdeMeshParam_def]
  exact contDiff_meshParam hc (contDiff_pdeSmoothMap Kss Ksy Ksc hc)

/-- Smoothness (`ContDiff ℝ ⊤`) of `pdeMeshParam` for any affine boundary-sliding parametrization
`cMap y = c₀ + L y`. -/
theorem contDiff_top_pdeMeshParam_affine {Nc Ny Ns : ℕ}
    (Kss : Matrix (Fin Ns) (Fin Ns) ℝ) (Ksy : Matrix (Fin Ns) (Fin Ny) ℝ)
    (Ksc : Matrix (Fin Ns) (Fin Nc) ℝ) (c₀ : EuclideanSpace ℝ (Fin Nc))
    (L : EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Nc)) :
    ContDiff ℝ ⊤ (pdeMeshParam Kss Ksy Ksc (fun y ↦ c₀ + L y)) :=
  contDiff_pdeMeshParam Kss Ksy Ksc (contDiff_const.add L.contDiff)

/-! ### 2. HOIST Objective, Levenberg–Marquardt Hessian, and SQP $\ell_1$ Merit Function -/

/-- Enriched DG shock-alignment objective `f_err(u, x) = (1 / 2) * ‖R u x‖ ^ 2`. -/
noncomputable def hoistErrObj {Nu Nx Nu' : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) : ℝ :=
  (1 / 2 : ℝ) * ‖R u x‖ ^ 2

lemma hoistErrObj_def {Nu Nx Nu' : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistErrObj R u x = (1 / 2 : ℝ) * ‖R u x‖ ^ 2 := by rfl

@[simp, grind =]
lemma hoistErrObj_apply {Nu Nx Nu' : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistErrObj R u x = (1 / 2 : ℝ) * ‖R u x‖ ^ 2 := by rfl

/-- Elementwise mesh distortion objective `f_msh(x) = (1 / 2) * ‖Rmsh x‖ ^ 2`. -/
noncomputable def hoistMshObj {Nx Ne : ℕ}
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (x : EuclideanSpace ℝ (Fin Nx)) : ℝ :=
  (1 / 2 : ℝ) * ‖Rmsh x‖ ^ 2

lemma hoistMshObj_def {Nx Ne : ℕ}
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (x : EuclideanSpace ℝ (Fin Nx)) : hoistMshObj Rmsh x = (1 / 2 : ℝ) * ‖Rmsh x‖ ^ 2 := by rfl

@[simp, grind =]
lemma hoistMshObj_apply {Nx Ne : ℕ}
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (x : EuclideanSpace ℝ (Fin Nx)) : hoistMshObj Rmsh x = (1 / 2 : ℝ) * ‖Rmsh x‖ ^ 2 := by rfl

/-- Combined HOIST objective `f(u, x) = f_err(u, x) + κ ^ 2 * f_msh(x)`. -/
noncomputable def hoistObj {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (κ : ℝ) (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) : ℝ :=
  hoistErrObj R u x + κ ^ 2 * hoistMshObj Rmsh x

lemma hoistObj_def {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (κ : ℝ) (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistObj R Rmsh κ u x = hoistErrObj R u x + κ ^ 2 * hoistMshObj Rmsh x := by rfl

@[simp, grind =]
lemma hoistObj_zero_kappa {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistObj R Rmsh 0 u x = hoistErrObj R u x := by simp [hoistObj_def]

@[simp, grind =]
lemma hoistObj_neg_kappa {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (κ : ℝ) (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistObj R Rmsh (-κ) u x = hoistObj R Rmsh κ u x := by simp [hoistObj_def]

/-- Nonnegativity of `hoistErrObj`. -/
theorem hoistErrObj_nonneg {Nu Nx Nu' : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    0 ≤ hoistErrObj R u x := by rw [hoistErrObj_def]; positivity

/-- Nonnegativity of `hoistMshObj`. -/
theorem hoistMshObj_nonneg {Nx Ne : ℕ}
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (x : EuclideanSpace ℝ (Fin Nx)) :
    0 ≤ hoistMshObj Rmsh x := by rw [hoistMshObj_def]; positivity

/-- Nonnegativity of `hoistObj`. -/
theorem hoistObj_nonneg {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (κ : ℝ) (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    0 ≤ hoistObj R Rmsh κ u x := by
  rw [hoistObj_def]
  exact add_nonneg (hoistErrObj_nonneg R u x)
    (mul_nonneg (sq_nonneg κ) (hoistMshObj_nonneg Rmsh x))

/-- Monotonicity of `hoistObj` with respect to the penalty magnitude `|κ|`. -/
theorem hoistObj_mono_abs_kappa {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    {κ₁ κ₂ : ℝ} (hκ : |κ₁| ≤ |κ₂|)
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistObj R Rmsh κ₁ u x ≤ hoistObj R Rmsh κ₂ u x := by
  rw [hoistObj_def, hoistObj_def]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr hκ) (hoistMshObj_nonneg Rmsh x))

/-- Zero characterization of `hoistErrObj`. -/
@[grind =]
theorem hoistErrObj_eq_zero_iff {Nu Nx Nu' : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistErrObj R u x = 0 ↔ R u x = 0 := by
  rw [hoistErrObj_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]; norm_num

/-- Zero characterization of `hoistMshObj`. -/
@[grind =]
theorem hoistMshObj_eq_zero_iff {Nx Ne : ℕ}
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistMshObj Rmsh x = 0 ↔ Rmsh x = 0 := by
  rw [hoistMshObj_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]; norm_num

/-- Exact zero characterization of the total HOIST objective: `hoistObj R Rmsh κ u x = 0` iff the
enriched alignment residual vanishes and either `κ = 0` or the mesh distortion residual vanishes. -/
theorem hoistObj_eq_zero_iff {Nu Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (κ : ℝ) (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    hoistObj R Rmsh κ u x = 0 ↔ R u x = 0 ∧ (κ = 0 ∨ Rmsh x = 0) := by
  rw [hoistObj_def, add_eq_zero_iff_of_nonneg (hoistErrObj_nonneg R u x)
    (mul_nonneg (sq_nonneg κ) (hoistMshObj_nonneg Rmsh x)),
    hoistErrObj_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, hoistMshObj_eq_zero_iff]

/-- Exact Fréchet derivative of the parametrized HOIST objective `z ↦ hoistObj R Rmsh κ z.1 (ϕ z.2)`
at `z₀ = (u₀, y₀)`. -/
theorem hasFDerivAt_hoistObj_param {Nu Ny Nx Nu' Ne : ℕ}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {dR : (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nx)) →L[ℝ]
      EuclideanSpace ℝ (Fin Nu')}
    {dRmsh : EuclideanSpace ℝ (Fin Nx) →L[ℝ] EuclideanSpace ℝ (Fin Ne)}
    {dϕ : EuclideanSpace ℝ (Fin Ny) →L[ℝ] EuclideanSpace ℝ (Fin Nx)}
    {z₀ : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)} (κ : ℝ)
    (hR : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nx) ↦ R p.1 p.2)
      dR (z₀.1, ϕ z₀.2))
    (hRmsh : HasFDerivAt Rmsh dRmsh (ϕ z₀.2))
    (hϕ : HasFDerivAt ϕ dϕ z₀.2) :
    let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin Nu)) (EuclideanSpace ℝ (Fin Ny))
    let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin Nu)) (EuclideanSpace ℝ (Fin Ny))
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) ↦
        hoistObj R Rmsh κ z.1 (ϕ z.2))
      ((innerSL ℝ (R z₀.1 (ϕ z₀.2))).comp (dR.comp (fstL.prod (dϕ.comp sndL))) +
        (κ ^ 2) • (innerSL ℝ (Rmsh (ϕ z₀.2))).comp ((dRmsh.comp dϕ).comp sndL)) z₀ := by
  intro fstL sndL
  have hpair : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) ↦ (z.1, ϕ z.2))
      (fstL.prod (dϕ.comp sndL)) z₀ :=
    fstL.hasFDerivAt.prodMk (HasFDerivAt.comp z₀ hϕ sndL.hasFDerivAt)
  have hRz := HasFDerivAt.comp z₀ hR hpair
  have hMz := HasFDerivAt.comp z₀ (HasFDerivAt.comp z₀.2 hRmsh hϕ) sndL.hasFDerivAt
  have herr := (hRz.norm_sq).const_mul (1 / 2 : ℝ)
  have hmsh := ((hMz.norm_sq).const_mul (1 / 2 : ℝ)).const_mul (κ ^ 2)
  have hsum := herr.add hmsh
  have hfn : (fun z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) ↦
        hoistObj R Rmsh κ z.1 (ϕ z.2)) =
      ((fun y : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) ↦
          (1 / 2 : ℝ) * ‖((fun p ↦ R p.1 p.2) ∘ fun z ↦ (z.1, ϕ z.2)) y‖ ^ 2) +
        fun y : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) ↦
          κ ^ 2 * ((1 / 2 : ℝ) * ‖((Rmsh ∘ ϕ) ∘ Prod.snd) y‖ ^ 2)) := by
    ext z; simp [hoistObj_def]
  have hlin : (1 / 2 : ℝ) • (2 • (innerSL ℝ (R z₀.1 (ϕ z₀.2))).comp
        (dR.comp (fstL.prod (dϕ.comp sndL)))) +
      (κ ^ 2) • ((1 / 2 : ℝ) • (2 • (innerSL ℝ (Rmsh (ϕ z₀.2))).comp
        ((dRmsh.comp dϕ).comp sndL))) =
      (innerSL ℝ (R z₀.1 (ϕ z₀.2))).comp (dR.comp (fstL.prod (dϕ.comp sndL))) +
        (κ ^ 2) • (innerSL ℝ (Rmsh (ϕ z₀.2))).comp ((dRmsh.comp dϕ).comp sndL) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
  rw [hfn, ← hlin]
  exact hsum

/-- Differentiability of `z ↦ hoistObj R Rmsh κ z.1 (ϕ z.2)` at `z₀`. -/
theorem differentiableAt_hoistObj_param {Nu Ny Nx Nu' Ne : ℕ}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {z₀ : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)} (κ : ℝ)
    (hR : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Nx) ↦ R p.1 p.2) (z₀.1, ϕ z₀.2))
    (hRmsh : DifferentiableAt ℝ Rmsh (ϕ z₀.2))
    (hϕ : DifferentiableAt ℝ ϕ z₀.2) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny) ↦
      hoistObj R Rmsh κ z.1 (ϕ z.2)) z₀ :=
  (hasFDerivAt_hoistObj_param κ hR.hasFDerivAt hRmsh.hasFDerivAt hϕ.hasFDerivAt).differentiableAt

/-- Stacked nonlinear least-squares residual `(R u (ϕ y), κ • Rmsh (ϕ y))` on the packed variable
space `EuclideanSpace ℝ (Fin (Nu + Ny))`. -/
noncomputable def hoistCombinedResidual {Nu Ny Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (w : EuclideanSpace ℝ (Fin (Nu + Ny))) : EuclideanSpace ℝ (Fin (Nu' + Ne)) :=
  assembleMeshDofs (R (constrDofProj w) (ϕ (unconstrDofProj w))) (κ • Rmsh (ϕ (unconstrDofProj w)))

lemma hoistCombinedResidual_def {Nu Ny Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (w : EuclideanSpace ℝ (Fin (Nu + Ny))) :
    hoistCombinedResidual R Rmsh ϕ κ w =
      assembleMeshDofs (R (constrDofProj w) (ϕ (unconstrDofProj w)))
        (κ • Rmsh (ϕ (unconstrDofProj w))) := by rfl

/-- Exact nonlinear least-squares representation `(1 / 2) * ‖F_κ(w)‖ ^ 2 = hoistObj` on packed
variables. -/
theorem half_norm_sq_hoistCombinedResidual {Nu Ny Nx Nu' Ne : ℕ}
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (w : EuclideanSpace ℝ (Fin (Nu + Ny))) :
    (1 / 2 : ℝ) * ‖hoistCombinedResidual R Rmsh ϕ κ w‖ ^ 2 =
      hoistObj R Rmsh κ (constrDofProj w) (ϕ (unconstrDofProj w)) := by
  rw [hoistCombinedResidual, norm_assembleMeshDofs_sq, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hoistObj_def, hoistErrObj_def, hoistMshObj_def]
  ring

/-- Gradient of the packed HOIST objective in terms of the stacked residual Jacobian `J` via
`Optimization.hasGradientAt_half_norm_sq`. -/
theorem hasGradientAt_hoistObj_packed {Nu Ny Nx Nu' Ne : ℕ}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ} {w : EuclideanSpace ℝ (Fin (Nu + Ny))}
    {f' : EuclideanSpace ℝ (Fin (Nu + Ny)) →L[ℝ] EuclideanSpace ℝ (Fin (Nu' + Ne))}
    {J : Matrix (Fin (Nu' + Ne)) (Fin (Nu + Ny)) ℝ}
    (hf : HasFDerivAt (hoistCombinedResidual R Rmsh ϕ κ) f' w)
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (Nu + Ny)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (Nu' + Ne)) ℝ).toBasis f'.toLinearMap) :
    HasGradientAt
      (fun v ↦ hoistObj R Rmsh κ (constrDofProj v) (ϕ (unconstrDofProj v)))
      (WithLp.toLp 2 (Jᵀ *ᵥ (hoistCombinedResidual R Rmsh ϕ κ w).ofLp)) w := by
  have hfun : (fun v ↦ hoistObj R Rmsh κ (constrDofProj v) (ϕ (unconstrDofProj v))) =
      fun v ↦ (1 / 2 : ℝ) * ‖hoistCombinedResidual R Rmsh ϕ κ v‖ ^ 2 :=
    funext fun v ↦ (half_norm_sq_hoistCombinedResidual R Rmsh ϕ κ v).symm
  rw [hfun]
  exact PaperLib.Optimization.hasGradientAt_half_norm_sq hf hJ

section
open PaperLib

/-- Symmetry and positive definiteness of the Levenberg–Marquardt Hessian approximation
`Optimization.lmMatrix J lam = Jᵀ * J + lam • 1` for any Jacobian `J` and positive damping
`0 < lam`. -/
theorem hoistLMMatrix_posDef {M Nz : ℕ} (J : Matrix (Fin M) (Fin Nz) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Optimization.lmMatrix J lam).IsHermitian ∧
      (Optimization.lmMatrix J lam).PosDef ∧
      IsUnit (Optimization.lmMatrix J lam) :=
  ⟨Optimization.lmMatrix_isHermitian J lam,
    Optimization.lmMatrix_posDef J hlam,
    Optimization.lmMatrix_isUnit J hlam⟩

/-- Concrete instantiation of Levenberg–Marquardt positive definiteness at the benchmark damping
parameters `10⁻⁴`, `10⁻¹`, and `1 / 2`. -/
theorem hoistLMMatrix_posDef_benchmarks {M Nz : ℕ} (J : Matrix (Fin M) (Fin Nz) ℝ) :
    (Optimization.lmMatrix J (10⁻¹ ^ 4 : ℝ)).PosDef ∧
      (Optimization.lmMatrix J (10⁻¹ : ℝ)).PosDef ∧
      (Optimization.lmMatrix J (1 / 2 : ℝ)).PosDef :=
  ⟨Optimization.lmMatrix_posDef J (by norm_num),
    Optimization.lmMatrix_posDef J (by norm_num),
    Optimization.lmMatrix_posDef J (by norm_num)⟩

end

/-- Feasible set of discrete DG conservation-law solutions `{(u, y) | r u (ϕ y) = 0}`. -/
def hoistFeasibleSet {Nu Ny Nx : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)) :
    Set (EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :=
  { z | r z.1 (ϕ z.2) = 0 }

lemma hoistFeasibleSet_def {Nu Ny Nx : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)) :
    hoistFeasibleSet r ϕ = { z | r z.1 (ϕ z.2) = 0 } := by rfl

@[simp, grind =]
lemma mem_hoistFeasibleSet_iff {Nu Ny Nx : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {z : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)} :
    z ∈ hoistFeasibleSet r ϕ ↔ r z.1 (ϕ z.2) = 0 := by rfl

/-- Global optimality predicate for the PDE-constrained HOIST optimization problem. -/
def IsHoistGlobalMin {Nu Ny Nx Nu' Ne : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu))
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) : Prop :=
  IsMinOn (fun z ↦ hoistObj R Rmsh κ z.1 (ϕ z.2)) (hoistFeasibleSet r ϕ) zStar ∧
    zStar ∈ hoistFeasibleSet r ϕ

lemma isHoistGlobalMin_def {Nu Ny Nx Nu' Ne : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu))
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    IsHoistGlobalMin r R Rmsh ϕ κ zStar =
      (IsMinOn (fun z ↦ hoistObj R Rmsh κ z.1 (ϕ z.2)) (hoistFeasibleSet r ϕ) zStar ∧
        zStar ∈ hoistFeasibleSet r ϕ) := by rfl

/-- Local optimality predicate for the non-convex PDE-constrained HOIST optimization problem. -/
def IsHoistLocalMin {Nu Ny Nx Nu' Ne : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu))
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) : Prop :=
  IsLocalMinOn (fun z ↦ hoistObj R Rmsh κ z.1 (ϕ z.2)) (hoistFeasibleSet r ϕ) zStar ∧
    zStar ∈ hoistFeasibleSet r ϕ

lemma isHoistLocalMin_def {Nu Ny Nx Nu' Ne : ℕ}
    (r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu))
    (R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    (κ : ℝ) (zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)) :
    IsHoistLocalMin r R Rmsh ϕ κ zStar =
      (IsLocalMinOn (fun z ↦ hoistObj R Rmsh κ z.1 (ϕ z.2)) (hoistFeasibleSet r ϕ) zStar ∧
        zStar ∈ hoistFeasibleSet r ϕ) := by rfl

/-- Every local HOIST minimizer satisfies exact discrete conservation-law feasibility. -/
theorem IsHoistLocalMin.r_eq_zero {Nu Ny Nx Nu' Ne : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu)}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ} {zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (h : IsHoistLocalMin r R Rmsh ϕ κ zStar) : r zStar.1 (ϕ zStar.2) = 0 := by exact h.2

/-- Every global HOIST minimizer is in particular a local HOIST minimizer. -/
theorem IsHoistGlobalMin.isHoistLocalMin {Nu Ny Nx Nu' Ne : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu)}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ} {zStar : EuclideanSpace ℝ (Fin Nu) × EuclideanSpace ℝ (Fin Ny)}
    (h : IsHoistGlobalMin r R Rmsh ϕ κ zStar) : IsHoistLocalMin r R Rmsh ϕ κ zStar := by
  exact ⟨h.1.isLocalMinOn, h.2⟩

/-- Exact shock-fitted zero-residual optimality: any pair `(u, y)` satisfying `r u (ϕ y) = 0`,
`R u (ϕ y) = 0`, and `κ = 0 ∨ Rmsh (ϕ y) = 0` is a global HOIST minimizer with objective `0`. -/
theorem isHoistGlobalMin_of_zero_residuals {Nu Ny Nx Nu' Ne : ℕ}
    {r : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu)}
    {R : EuclideanSpace ℝ (Fin Nu) → EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nu')}
    {Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne)}
    {ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx)}
    {κ : ℝ} {u : EuclideanSpace ℝ (Fin Nu)} {y : EuclideanSpace ℝ (Fin Ny)}
    (hr : r u (ϕ y) = 0) (hR : R u (ϕ y) = 0) (hκm : κ = 0 ∨ Rmsh (ϕ y) = 0) :
    IsHoistGlobalMin r R Rmsh ϕ κ (u, y) ∧ hoistObj R Rmsh κ u (ϕ y) = 0 := by
  have hobj0 : hoistObj R Rmsh κ u (ϕ y) = 0 :=
    (hoistObj_eq_zero_iff R Rmsh κ u (ϕ y)).mpr ⟨hR, hκm⟩
  refine ⟨⟨fun z _ ↦ ?_, hr⟩, hobj0⟩
  change hoistObj R Rmsh κ u (ϕ y) ≤ hoistObj R Rmsh κ z.1 (ϕ z.2)
  rw [hobj0]
  exact hoistObj_nonneg R Rmsh κ z.1 (ϕ z.2)

/-- Single sequential quadratic programming (SQP) line-search update `z + α • dz`. -/
noncomputable def sqpStep {Nz : ℕ} (z dz : EuclideanSpace ℝ (Fin Nz)) (α : ℝ) :
    EuclideanSpace ℝ (Fin Nz) :=
  z + α • dz

lemma sqpStep_def {Nz : ℕ} (z dz : EuclideanSpace ℝ (Fin Nz)) (α : ℝ) :
    sqpStep z dz α = z + α • dz := by rfl

@[simp, grind =]
lemma sqpStep_zero_alpha {Nz : ℕ} (z dz : EuclideanSpace ℝ (Fin Nz)) :
    sqpStep z dz 0 = z := by simp [sqpStep]

@[simp, grind =]
lemma sqpStep_zero_dir {Nz : ℕ} (z : EuclideanSpace ℝ (Fin Nz)) (α : ℝ) :
    sqpStep z 0 α = z := by simp [sqpStep]

/-- Iterative SQP trajectory generated from `z0` by search directions `dz` and step lengths `α`. -/
noncomputable def sqpTrajectory {Nz : ℕ} (z0 : EuclideanSpace ℝ (Fin Nz))
    (dz : ℕ → EuclideanSpace ℝ (Fin Nz)) (α : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin Nz)
  | 0 => z0
  | i + 1 => sqpStep (sqpTrajectory z0 dz α i) (dz i) (α i)

@[simp, grind =]
lemma sqpTrajectory_zero {Nz : ℕ} (z0 : EuclideanSpace ℝ (Fin Nz))
    (dz : ℕ → EuclideanSpace ℝ (Fin Nz)) (α : ℕ → ℝ) : sqpTrajectory z0 dz α 0 = z0 := by rfl

@[simp, grind =]
lemma sqpTrajectory_succ {Nz : ℕ} (z0 : EuclideanSpace ℝ (Fin Nz))
    (dz : ℕ → EuclideanSpace ℝ (Fin Nz)) (α : ℕ → ℝ) (i : ℕ) :
    sqpTrajectory z0 dz α (i + 1) = sqpStep (sqpTrajectory z0 dz α i) (dz i) (α i) := by rfl

/-- Telescoping partial-sum representation of `sqpTrajectory`. -/
theorem sqpTrajectory_eq_add_sum {Nz : ℕ} (z0 : EuclideanSpace ℝ (Fin Nz))
    (dz : ℕ → EuclideanSpace ℝ (Fin Nz)) (α : ℕ → ℝ) (k : ℕ) :
    sqpTrajectory z0 dz α k = z0 + ∑ i ∈ Finset.range k, α i • dz i := by
  induction k with
  | zero => simp
  | succ k ih => rw [sqpTrajectory_succ, sqpStep_def, ih, Finset.sum_range_succ, add_assoc]

/-- Coordinate $\ell_1$ norm `∑ i, |v i|` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def l1NormVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ i : Fin m, |v i|

lemma l1NormVec_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l1NormVec v = ∑ i : Fin m, |v i| := by rfl

@[simp, grind =]
lemma l1NormVec_zero {m : ℕ} : l1NormVec (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [l1NormVec]

/-- Nonnegativity of `l1NormVec`. -/
theorem l1NormVec_nonneg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ l1NormVec v := by
  rw [l1NormVec_def]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Zero characterization of `l1NormVec`. -/
@[simp, grind =]
theorem l1NormVec_eq_zero_iff {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l1NormVec v = 0 ↔ v = 0 := by
  rw [l1NormVec_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (v i))]
  refine ⟨fun h ↦ ?_, fun hv i _ ↦ by simp [hv]⟩
  ext i; exact abs_eq_zero.mp (h i (Finset.mem_univ i))

/-- Subadditivity of `l1NormVec`. -/
theorem l1NormVec_add_le {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    l1NormVec (u + v) ≤ l1NormVec u + l1NormVec v := by
  rw [l1NormVec_def, l1NormVec_def, l1NormVec_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Absolute homogeneity of `l1NormVec`. -/
@[simp, grind =]
theorem l1NormVec_smul {m : ℕ} (a : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    l1NormVec (a • v) = |a| * l1NormVec v := by
  rw [l1NormVec_def, l1NormVec_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ abs_mul a (v i)

private lemma l1NormVec_le_card_mul_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l1NormVec v ≤ (m : ℝ) * ‖v‖ := by
  rw [l1NormVec_def]
  calc
    ∑ i : Fin m, |v i| ≤ ∑ _i : Fin m, ‖v‖ :=
      Finset.sum_le_sum fun i _ ↦ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    _ = (m : ℝ) * ‖v‖ := by simp

/-- Exact-penalty $\ell_1$ merit function `f z + μMerit * ‖c z‖₁` for SQP line search. -/
noncomputable def l1Merit {Nz Nu : ℕ}
    (f : EuclideanSpace ℝ (Fin Nz) → ℝ)
    (c : EuclideanSpace ℝ (Fin Nz) → EuclideanSpace ℝ (Fin Nu))
    (μMerit : ℝ) (z : EuclideanSpace ℝ (Fin Nz)) : ℝ :=
  f z + μMerit * l1NormVec (c z)

lemma l1Merit_def {Nz Nu : ℕ}
    (f : EuclideanSpace ℝ (Fin Nz) → ℝ)
    (c : EuclideanSpace ℝ (Fin Nz) → EuclideanSpace ℝ (Fin Nu))
    (μMerit : ℝ) (z : EuclideanSpace ℝ (Fin Nz)) :
    l1Merit f c μMerit z = f z + μMerit * l1NormVec (c z) := by rfl

/-- Exact-penalty SQP directional descent inequality: when `(dz, lam)` solves the linearized KKT
equations `B.mulVec dz + gradF - Jcᵀ.mulVec lam = 0` and `c z + Jc.mulVec dz = 0` with
`B.PosDef` and `∀ i, |lam i| ≤ μMerit`, the linearized directional derivative of `l1Merit` is
bounded above by `-(dotProduct dz (B.mulVec dz)) - ∑ i, (μMerit - |lam i|) * |c z i| ≤ 0`. -/
theorem sqp_l1Merit_directional_descent_le {Nz Nu : ℕ}
    {B : Matrix (Fin Nz) (Fin Nz) ℝ} (hB : B.PosDef) {Jc : Matrix (Fin Nu) (Fin Nz) ℝ}
    {gradF dz : EuclideanSpace ℝ (Fin Nz)}
    {c : EuclideanSpace ℝ (Fin Nz) → EuclideanSpace ℝ (Fin Nu)} {z : EuclideanSpace ℝ (Fin Nz)}
    {lam : EuclideanSpace ℝ (Fin Nu)} {μMerit : ℝ}
    (hkkt_stat : B.mulVec dz + gradF - Jcᵀ.mulVec lam = 0)
    (hkkt_lin : (c z : Fin Nu → ℝ) + Jc.mulVec dz = 0)
    (hμ : ∀ i : Fin Nu, |lam i| ≤ μMerit) :
    inner ℝ gradF dz - μMerit * l1NormVec (c z) ≤
      -(dotProduct dz (B.mulVec dz)) - ∑ i : Fin Nu, (μMerit - |lam i|) * |c z i| ∧
      -(dotProduct dz (B.mulVec dz)) - ∑ i : Fin Nu, (μMerit - |lam i|) * |c z i| ≤ 0 := by
  have hgrad : (gradF : Fin Nz → ℝ) = Jcᵀ.mulVec lam - B.mulVec dz := by
    ext j
    have hj := congrFun hkkt_stat j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢
    linarith
  have hJc_dz : Jc.mulVec dz = -(c z : Fin Nu → ℝ) := eq_neg_of_add_eq_zero_right hkkt_lin
  have hinner : inner ℝ gradF dz =
      -(dotProduct (c z) lam) - dotProduct dz (B.mulVec dz) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hgrad, dotProduct_sub]
    have htrans : dotProduct (dz : Fin Nz → ℝ) (Jcᵀ.mulVec lam) = -(dotProduct (c z) lam) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hJc_dz, neg_dotProduct]
    linarith
  have hsum_term : -(dotProduct (c z) lam) - μMerit * l1NormVec (c z) ≤
      -∑ i : Fin Nu, (μMerit - |lam i|) * |c z i| := by
    rw [dotProduct, l1NormVec_def, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : -(c z i * lam i) ≤ |lam i| * |c z i| := by
      calc
        -(c z i * lam i) ≤ |c z i * lam i| := neg_le_abs _
        _ = |lam i| * |c z i| := by rw [abs_mul, mul_comm]
    linarith
  have hquad_nn : 0 ≤ dotProduct (dz : Fin Nz → ℝ) (B.mulVec dz) := by
    simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg dz
  have hpen_nn : 0 ≤ ∑ i : Fin Nu, (μMerit - |lam i|) * |c z i| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hμ i)) (abs_nonneg (c z i))
  exact ⟨by linarith, by linarith⟩

/-- Strict directional descent of the SQP $\ell_1$ merit model whenever `B.PosDef`,
`∀ i, |lam i| < μMerit`, and `dz ≠ 0 ∨ c z ≠ 0`. -/
theorem sqp_l1Merit_directional_descent_neg {Nz Nu : ℕ}
    {B : Matrix (Fin Nz) (Fin Nz) ℝ} (hB : B.PosDef) {Jc : Matrix (Fin Nu) (Fin Nz) ℝ}
    {gradF dz : EuclideanSpace ℝ (Fin Nz)}
    {c : EuclideanSpace ℝ (Fin Nz) → EuclideanSpace ℝ (Fin Nu)} {z : EuclideanSpace ℝ (Fin Nz)}
    {lam : EuclideanSpace ℝ (Fin Nu)} {μMerit : ℝ}
    (hkkt_stat : B.mulVec dz + gradF - Jcᵀ.mulVec lam = 0)
    (hkkt_lin : (c z : Fin Nu → ℝ) + Jc.mulVec dz = 0)
    (hμ : ∀ i : Fin Nu, |lam i| < μMerit) (hne : dz ≠ 0 ∨ c z ≠ 0) :
    inner ℝ gradF dz - μMerit * l1NormVec (c z) < 0 := by
  have hle := (sqp_l1Merit_directional_descent_le hB hkkt_stat hkkt_lin (fun i ↦ (hμ i).le)).1
  have hquad_nn : 0 ≤ dotProduct (dz : Fin Nz → ℝ) (B.mulVec dz) := by
    simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg dz
  have hpen_nn : 0 ≤ ∑ i : Fin Nu, (μMerit - |lam i|) * |c z i| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hμ i).le) (abs_nonneg (c z i))
  rcases hne with hdz | hcz
  · have hdz_coe : (dz : Fin Nz → ℝ) ≠ 0 := fun h0 ↦ hdz (by ext i; exact congrFun h0 i)
    have hquad_pos : 0 < dotProduct (dz : Fin Nz → ℝ) (B.mulVec dz) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hdz_coe
    linarith
  · have hex : ∃ i₀ : Fin Nu, c z i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hcz (by ext i; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm_pos : 0 < (μMerit - |lam i₀|) * |c z i₀| :=
      mul_pos (sub_pos.mpr (hμ i₀)) (abs_pos.mpr hi₀)
    have hsum_pos : 0 < ∑ i : Fin Nu, (μMerit - |lam i|) * |c z i| :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hμ i).le) (abs_nonneg (c z i)))
        (Finset.mem_univ i₀))
    linarith

/-- Nonlinear line-search decrease of `l1Merit` along `sqpStep z dz α`: when `(dz, lam)` solves
the linearized SQP KKT equations with `B.PosDef`, `∀ i, |lam i| < μMerit` (`0 ≤ μMerit`), and
`dz ≠ 0 ∨ c z ≠ 0`, there exists `α₀ > 0` such that `l1Merit` strictly decreases for every step
length `α ∈ Ioo 0 α₀`. -/
theorem exists_sqpStep_l1Merit_lt {Nz Nu : ℕ}
    {f : EuclideanSpace ℝ (Fin Nz) → ℝ}
    {c : EuclideanSpace ℝ (Fin Nz) → EuclideanSpace ℝ (Fin Nu)}
    {z gradF dz : EuclideanSpace ℝ (Fin Nz)}
    {JcLin : EuclideanSpace ℝ (Fin Nz) →L[ℝ] EuclideanSpace ℝ (Fin Nu)}
    {B : Matrix (Fin Nz) (Fin Nz) ℝ} (hB : B.PosDef) {Jc : Matrix (Fin Nu) (Fin Nz) ℝ}
    {lam : EuclideanSpace ℝ (Fin Nu)} {μMerit : ℝ} (hμ0 : 0 ≤ μMerit)
    (hf : HasGradientAt f gradF z) (hc : HasFDerivAt c JcLin z)
    (hJc : ∀ v : EuclideanSpace ℝ (Fin Nz), (JcLin v : Fin Nu → ℝ) = Jc.mulVec v)
    (hkkt_stat : B.mulVec dz + gradF - Jcᵀ.mulVec lam = 0)
    (hkkt_lin : (c z : Fin Nu → ℝ) + Jc.mulVec dz = 0)
    (hμ : ∀ i : Fin Nu, |lam i| < μMerit) (hne : dz ≠ 0 ∨ c z ≠ 0) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Ioo 0 α₀,
      l1Merit f c μMerit (sqpStep z dz α) < l1Merit f c μMerit z := by
  let Δ : ℝ := inner ℝ gradF dz - μMerit * l1NormVec (c z)
  have hΔ : Δ < 0 := sqp_l1Merit_directional_descent_neg hB hkkt_stat hkkt_lin hμ hne
  have hray_z : ∀ α : ℝ, HasDerivAt (fun t : ℝ ↦ z + t • dz) dz α := fun α ↦ by
    simpa using ((hasDerivAt_id α).smul_const dz).const_add z
  have hz0 : z + (0 : ℝ) • dz = z := by simp
  have hf_ray : HasDerivAt (fun α : ℝ ↦ f (z + α • dz)) (inner ℝ gradF dz) 0 := by
    have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin Nz)) gradF)
        (z + (0 : ℝ) • dz) := by rwa [hz0]
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf0.comp_hasDerivAt 0 (hray_z 0)
  have hc_ray : HasDerivAt (fun α : ℝ ↦ c (z + α • dz)) (JcLin dz) 0 := by
    have hc0 : HasFDerivAt c JcLin (z + (0 : ℝ) • dz) := by rwa [hz0]
    simpa [Function.comp_def] using hc0.comp_hasDerivAt 0 (hray_z 0)
  have hJc_dz : JcLin dz = -c z := by
    ext i; rw [hJc dz]
    have hi := congrFun hkkt_lin i
    simp only [Pi.add_apply, Pi.zero_apply, PiLp.neg_apply] at hi ⊢
    linarith
  have hrem_deriv :=
    (hc_ray.sub_const (c z)).sub ((hasDerivAt_id' (0 : ℝ)).smul_const (JcLin dz))
  have hpos_compl : Ioi (0 : ℝ) ⊆ {0}ᶜ :=
    fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt ht)
  have hslope_f := (hasDerivAt_iff_tendsto_slope.mp hf_ray).mono_left
    (nhdsWithin_mono 0 hpos_compl)
  have hslope_c := (hasDerivAt_iff_tendsto_slope.mp hrem_deriv).norm.mono_left
    (nhdsWithin_mono 0 hpos_compl)
  let gRem : ℝ → EuclideanSpace ℝ (Fin Nu) :=
    (fun x : ℝ ↦ c (z + x • dz) - c z) - fun α : ℝ ↦ α • JcLin dz
  have htend : Tendsto
      (fun α : ℝ ↦ slope (fun t ↦ f (z + t • dz)) 0 α - μMerit * l1NormVec (c z) +
        μMerit * (Nu : ℝ) * ‖slope gRem 0 α‖)
      (𝓝[>] 0) (𝓝 Δ) := by
    have hlim := (hslope_f.sub (tendsto_const_nhds (x := μMerit * l1NormVec (c z)))).add
      (hslope_c.const_mul (μMerit * (Nu : ℝ)))
    simpa [Δ, gRem] using hlim
  have hev := eventually_nhdsWithin_iff.mp (htend.eventually (gt_mem_nhds hΔ))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hα_lt_δ : α < δ := lt_of_lt_of_le hα.2 (min_le_left _ _)
  have hα_le_1 : α ≤ 1 := le_trans hα.2.le (min_le_right _ _)
  have hbound_slope := hδ (by simpa [Real.dist_eq, abs_of_pos hα_pos] using hα_lt_δ) hα_pos
  let rem := c (z + α • dz) - c z - α • JcLin dz
  have hcz_decomp : c (z + α • dz) = (1 - α) • c z + rem := by
    simp only [rem, hJc_dz, smul_neg, sub_neg_eq_add, sub_smul, one_smul]; abel
  have hl1_le : l1NormVec (c (z + α • dz)) ≤
      (1 - α) * l1NormVec (c z) + (Nu : ℝ) * ‖rem‖ := by
    rw [hcz_decomp]
    calc
      l1NormVec ((1 - α) • c z + rem)
          ≤ l1NormVec ((1 - α) • c z) + l1NormVec rem := l1NormVec_add_le _ _
      _ = |1 - α| * l1NormVec (c z) + l1NormVec rem := by rw [l1NormVec_smul]
      _ = (1 - α) * l1NormVec (c z) + l1NormVec rem := by
            rw [abs_of_nonneg (sub_nonneg.mpr hα_le_1)]
      _ ≤ (1 - α) * l1NormVec (c z) + (Nu : ℝ) * ‖rem‖ :=
            add_le_add le_rfl (l1NormVec_le_card_mul_norm rem)
  have hslope_f_eq : slope (fun t ↦ f (z + t • dz)) 0 α = (f (z + α • dz) - f z) / α := by
    simp [slope_def_field]
  have hslope_c_eq : ‖slope gRem 0 α‖ = ‖rem‖ / α := by
    rw [slope_def_module]
    simp only [gRem, Pi.sub_apply, zero_smul, add_zero, sub_self, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hα_pos, div_eq_inv_mul, rem]
  rw [hslope_f_eq, hslope_c_eq] at hbound_slope
  have hmul_α := mul_neg_of_pos_of_neg hα_pos hbound_slope
  have hexpand : α * ((f (z + α • dz) - f z) / α - μMerit * l1NormVec (c z) +
      μMerit * (Nu : ℝ) * (‖rem‖ / α)) =
      (f (z + α • dz) - f z) - α * μMerit * l1NormVec (c z) + μMerit * ((Nu : ℝ) * ‖rem‖) := by
    field_simp [ne_of_gt hα_pos]
  rw [hexpand] at hmul_α
  have hmerit_diff : l1Merit f c μMerit (sqpStep z dz α) - l1Merit f c μMerit z ≤
      (f (z + α • dz) - f z) - α * μMerit * l1NormVec (c z) + μMerit * ((Nu : ℝ) * ‖rem‖) := by
    rw [l1Merit_def, l1Merit_def, sqpStep_def]
    have hμ_l1 := mul_le_mul_of_nonneg_left hl1_le hμ0
    linarith
  linarith

end Papers.arxiv_2304_11427
