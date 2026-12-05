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

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Discrete 2D Grid Operators, Box Constraints, and Tomographic Variational Objectives

Formalizes the discrete 2D forward-difference gradient with reflecting (Neumann) boundary
conditions, discrete Laplacian, box constraint geometry and projection, normal-cone
characterization, soft-thresholding shrinkage bridge, and the TV and $L_1 / L_2$ variational
objective functionals of Breckling et al. (`arXiv:2303.08292v1`).

## Main declarations

- **Discrete 2D operators**: `gradR`, `gradY`, `grad2D`,
  `grad2DCLM`, `grad2DAdj`, `laplacian2D`,
  `isSelfAdjoint_laplacian2D`, `inner_laplacian2D_eq_neg_sq`,
  `inner_laplacian2D_nonpos`, `norm_grad2D_sq_eq`,
  `anisotropicTVNorm_eq`, `mem_ker_grad2D_iff`,
  `ker_inf_ker_grad2D_eq_bot_iff`, `ker_inf_ker_eq_bot_of_ker_eq_bot`.
- **Box constraints, projection, normal cones, and shrinkage**: `boxSet`,
  `convex_boxSet`, `isClosed_boxSet`, `isCompact_boxSet`,
  `nonempty_boxSet_iff`, `boxProj`, `boxProj_eq_clampBox`,
  `boxProj_mem_boxSet`, `boxProj_eq_self`, `boxProj_idem`,
  `norm_boxProj_sub_le`, `lipschitzWith_one_boxProj`,
  `continuous_boxProj`, `eq_boxProj_iff_var`,
  `isMinOn_norm_sq_iff_eq_boxProj`,
  `innerSL_mem_frechetNormalCone_boxSet_iff`,
  `boxProj_add_eq_self_iff_mem_frechetNormalCone`,
  `tendsto_boxSet_normal_of_tendsto`, `softThreshold_apply_eq_sign_mul_max`,
  `isMinOn_l1Norm_proximal_softThreshold`,
  `proximal_l1Norm_le_forall_iff_eq_softThreshold`.
- **Paper objective functionals**: `tvObj`, `constrainedTVObj`,
  `l1L2Reg`, `l1L2Obj`, `constrainedL1L2Obj`,
  `isMinOn_tvObj_iff_univ`, `isMinOn_l1L2Obj_iff_univ`,
  `convexOn_l1Norm_comp`, `convexOn_half_norm_sq_sub`,
  `convexOn_tvObj`, `convex_epigraph_constrainedTVObj`,
  `l1L2Reg_eq_zero_iff`, `one_le_l1L2Reg_of_ne_zero`,
  `l1L2Reg_le_sqrt_card`, `l1L2Reg_smul`, `nonneg_l1L2Obj`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2303.08292v1`):

- `\eqref{eqn::tvmin}`: `tvObj`, `constrainedTVObj`,
  `convexOn_l1Norm_comp`, `convexOn_half_norm_sq_sub`,
  `convexOn_tvObj`.
- `\eqref{eqn::l1_l2}`: `l1L2Reg`, `one_le_l1L2Reg_of_ne_zero`,
  `l1L2Reg_le_sqrt_card`, `l1L2Reg_smul`.
- `\eqref{eqn:main_prob}`: `l1L2Obj`, `constrainedL1L2Obj`,
  `nonneg_l1L2Obj`.
- Section 2 (`ex_article.tex`, lines 117–137): `gradR`, `gradY`,
  `grad2D`, `grad2D_zero_apply`, `grad2D_one_apply`,
  `grad2DCLM`, `grad2DAdj`, `laplacian2D`,
  `isSelfAdjoint_laplacian2D`, `inner_laplacian2D_eq_neg_sq`,
  `inner_laplacian2D_nonpos`, `anisotropicTVNorm_eq`,
  `mem_ker_grad2D_iff`, `softThreshold_apply_eq_sign_mul_max`,
  `isMinOn_l1Norm_proximal_softThreshold`.
- Section 2.2 (`\ref{alg:box}`, `\ref{alg:boxtv}`, and convergence discussion):
  `ker_inf_ker_grad2D_eq_bot_iff`, `ker_inf_ker_eq_bot_of_ker_eq_bot`,
  `boxSet`, `boxProj`, `boxProj_eq_clampBox`,
  `eq_boxProj_iff_var`, `isMinOn_norm_sq_iff_eq_boxProj`,
  `innerSL_mem_frechetNormalCone_boxSet_iff`,
  `tendsto_boxSet_normal_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_08292

/-! ### 1. Discrete 2D Grid Operators with Reflecting Boundary Conditions -/

section DiscreteOperators

/-- Discrete forward-difference gradient operator $\nabla_r$ in the first grid coordinate with
reflecting (Neumann) boundary condition at the right edge on `EuclideanSpace ℝ (Fin n × Fin m)`. -/
def gradR (n m : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) where
  toFun f := WithLp.toLp 2 fun p ↦
    if h : (p.1 : ℕ) + 1 < n then f (⟨(p.1 : ℕ) + 1, h⟩, p.2) - f p else 0
  map_add' f g := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext p
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Definitional unfolding of `gradR`. -/
lemma gradR_def (n m : ℕ) :
    gradR n m =
      { toFun := fun f ↦ WithLp.toLp 2 fun p ↦
          if h : (p.1 : ℕ) + 1 < n then f (⟨(p.1 : ℕ) + 1, h⟩, p.2) - f p else 0
        map_add' := (gradR n m).map_add'
        map_smul' := (gradR n m).map_smul' } := rfl

/-- Coordinate evaluation of `gradR`. -/
@[simp, grind =]
lemma gradR_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) (p : Fin n × Fin m) :
    gradR n m f p =
      if h : (p.1 : ℕ) + 1 < n then f (⟨(p.1 : ℕ) + 1, h⟩, p.2) - f p else 0 := rfl

/-- Discrete forward-difference gradient operator $\nabla_y$ in the second grid coordinate with
reflecting (Neumann) boundary condition at the bottom edge on `EuclideanSpace ℝ (Fin n × Fin m)`.
-/
def gradY (n m : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) where
  toFun f := WithLp.toLp 2 fun p ↦
    if h : (p.2 : ℕ) + 1 < m then f (p.1, ⟨(p.2 : ℕ) + 1, h⟩) - f p else 0
  map_add' f g := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext p
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Definitional unfolding of `gradY`. -/
lemma gradY_def (n m : ℕ) :
    gradY n m =
      { toFun := fun f ↦ WithLp.toLp 2 fun p ↦
          if h : (p.2 : ℕ) + 1 < m then f (p.1, ⟨(p.2 : ℕ) + 1, h⟩) - f p else 0
        map_add' := (gradY n m).map_add'
        map_smul' := (gradY n m).map_smul' } := rfl

/-- Coordinate evaluation of `gradY`. -/
@[simp, grind =]
lemma gradY_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) (p : Fin n × Fin m) :
    gradY n m f p =
      if h : (p.2 : ℕ) + 1 < m then f (p.1, ⟨(p.2 : ℕ) + 1, h⟩) - f p else 0 := rfl

/-- Stacked 2D discrete forward-difference gradient $\nabla f = (\nabla_r f, \nabla_y f)$ mapping
`EuclideanSpace ℝ (Fin n × Fin m)` to `EuclideanSpace ℝ (Fin n × Fin m × Fin 2)`. -/
def grad2D (n m : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin m × Fin 2) where
  toFun f := WithLp.toLp 2 fun p ↦
    if p.2.2 = 0 then gradR n m f (p.1, p.2.1) else gradY n m f (p.1, p.2.1)
  map_add' f g := by
    ext p
    dsimp only [PiLp.add_apply, PiLp.toLp_apply]
    split_ifs <;> simp
  map_smul' c f := by
    ext p
    dsimp only [PiLp.smul_apply, PiLp.toLp_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Definitional unfolding of `grad2D`. -/
lemma grad2D_def (n m : ℕ) :
    grad2D n m =
      { toFun := fun f ↦ WithLp.toLp 2 fun p ↦
          if p.2.2 = 0 then gradR n m f (p.1, p.2.1) else gradY n m f (p.1, p.2.1)
        map_add' := (grad2D n m).map_add'
        map_smul' := (grad2D n m).map_smul' } := rfl

/-- Coordinate evaluation of `grad2D`. -/
@[simp, grind =]
lemma grad2D_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m))
    (p : Fin n × Fin m × Fin 2) :
    grad2D n m f p =
      if p.2.2 = 0 then gradR n m f (p.1, p.2.1) else gradY n m f (p.1, p.2.1) := rfl

/-- The first component (`k = 0`) of `grad2D` equals `gradR`. -/
lemma grad2D_zero_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    grad2D n m f (i, j, 0) = gradR n m f (i, j) := by
  simp [grad2D_apply]

/-- The second component (`k = 1`) of `grad2D` equals `gradY`. -/
lemma grad2D_one_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    grad2D n m f (i, j, 1) = gradY n m f (i, j) := by
  simp [grad2D_apply]

/-- Continuous linear map lift of `grad2D` on finite-dimensional Euclidean grid
space. -/
noncomputable def grad2DCLM (n m : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin m × Fin 2) :=
  (grad2D n m).toContinuousLinearMap

/-- Definitional unfolding of `grad2DCLM`. -/
lemma grad2DCLM_def (n m : ℕ) :
    grad2DCLM n m = (grad2D n m).toContinuousLinearMap := rfl

/-- Pointwise evaluation of `grad2DCLM` agrees with `grad2D`. -/
@[simp, grind =]
lemma grad2DCLM_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    grad2DCLM n m f = grad2D n m f := rfl

/-- Underlying linear map of `grad2DCLM`. -/
@[simp]
lemma toLinearMap_grad2DCLM (n m : ℕ) :
    (grad2DCLM n m).toLinearMap = grad2D n m := rfl

/-- Hilbert space adjoint $\nabla^T$ of `grad2DCLM`. -/
noncomputable def grad2DAdj (n m : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin m × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  (grad2DCLM n m).adjoint

/-- Definitional unfolding of `grad2DAdj`. -/
lemma grad2DAdj_def (n m : ℕ) : grad2DAdj n m = (grad2DCLM n m).adjoint := rfl

/-- Left adjoint inner-product identity for `grad2DAdj`. -/
lemma inner_grad2DAdj_left (n m : ℕ) (g : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    ⟪grad2DAdj n m g, f⟫_ℝ = ⟪g, grad2D n m f⟫_ℝ := by
  rw [grad2DAdj_def, ContinuousLinearMap.adjoint_inner_left, grad2DCLM_apply]

/-- Right adjoint inner-product identity for `grad2DAdj`. -/
lemma inner_grad2DAdj_right (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m))
    (g : EuclideanSpace ℝ (Fin n × Fin m × Fin 2)) :
    ⟪f, grad2DAdj n m g⟫_ℝ = ⟪grad2D n m f, g⟫_ℝ := by
  rw [grad2DAdj_def, ContinuousLinearMap.adjoint_inner_right, grad2DCLM_apply]

/-- Discrete 2D Laplace operator $\triangle = -\nabla^T \nabla$ with reflecting (Neumann) boundary
conditions. -/
noncomputable def laplacian2D (n m : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  -(grad2DAdj n m).comp (grad2DCLM n m)

/-- Definitional unfolding of `laplacian2D`. -/
lemma laplacian2D_def (n m : ℕ) :
    laplacian2D n m = -(grad2DAdj n m).comp (grad2DCLM n m) := rfl

/-- Pointwise evaluation of `laplacian2D`. -/
@[simp, grind =]
lemma laplacian2D_apply (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    laplacian2D n m f = -grad2DAdj n m (grad2D n m f) := rfl

/-- `laplacian2D` is self-adjoint on `EuclideanSpace ℝ (Fin n × Fin m)`. -/
theorem isSelfAdjoint_laplacian2D (n m : ℕ) : IsSelfAdjoint (laplacian2D n m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', laplacian2D_def, map_neg,
    ContinuousLinearMap.adjoint_comp, grad2DAdj_def, ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form identity for `laplacian2D`:
$\langle \triangle f, f \rangle = -\|\nabla f\|_2^2$. -/
theorem inner_laplacian2D_eq_neg_sq (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    ⟪laplacian2D n m f, f⟫_ℝ = -‖grad2D n m f‖ ^ 2 := by
  rw [laplacian2D_apply, inner_neg_left, inner_grad2DAdj_left, real_inner_self_eq_norm_sq]

/-- Negative semidefiniteness of `laplacian2D`:
$\langle \triangle f, f \rangle \le 0$ for all grid functions $f$. -/
theorem inner_laplacian2D_nonpos (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    ⟪laplacian2D n m f, f⟫_ℝ ≤ 0 := by
  rw [inner_laplacian2D_eq_neg_sq]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Anisotropic total variation decomposition:
$\|\nabla f\|_1 = \|\nabla_r f\|_1 + \|\nabla_y f\|_1$. -/
theorem anisotropicTVNorm_eq (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    EuclideanSpace.l1Norm (grad2D n m f) =
      EuclideanSpace.l1Norm (gradR n m f) + EuclideanSpace.l1Norm (gradY n m f) := by
  rw [EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, grad2D_zero_apply, grad2D_one_apply]

/-- Squared Euclidean norm decomposition for `grad2D`:
$\|\nabla f\|_2^2 = \|\nabla_r f\|_2^2 + \|\nabla_y f\|_2^2$. -/
theorem norm_grad2D_sq_eq (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    ‖grad2D n m f‖ ^ 2 = ‖gradR n m f‖ ^ 2 + ‖gradY n m f‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, grad2D_zero_apply, grad2D_one_apply]

private lemma eq_zero_coord_fst {n m : ℕ} {f : EuclideanSpace ℝ (Fin n × Fin m)}
    (hgrad : gradR n m f = 0) :
    ∀ (k : ℕ) (hk : k < n) (j : Fin m),
      f (⟨k, hk⟩, j) = f (⟨0, Nat.zero_lt_of_lt hk⟩, j) := by
  intro k
  induction k with
  | zero => intro hk j; rfl
  | succ k ih =>
    intro hk1 j
    have hk : k < n := Nat.lt_of_succ_lt hk1
    have hstep : gradR n m f (⟨k, hk⟩, j) = 0 := by rw [hgrad]; rfl
    simp only [gradR_apply, hk1, ↓reduceDIte] at hstep
    calc f (⟨k + 1, hk1⟩, j) = f (⟨k, hk⟩, j) := sub_eq_zero.mp hstep
      _ = f (⟨0, Nat.zero_lt_of_lt hk⟩, j) := ih hk j

private lemma eq_zero_coord_snd {n m : ℕ} {f : EuclideanSpace ℝ (Fin n × Fin m)}
    (hgrad : gradY n m f = 0) :
    ∀ (i : Fin n) (l : ℕ) (hl : l < m),
      f (i, ⟨l, hl⟩) = f (i, ⟨0, Nat.zero_lt_of_lt hl⟩) := by
  intro i l
  induction l with
  | zero => intro hl; rfl
  | succ l ih =>
    intro hl1
    have hl : l < m := Nat.lt_of_succ_lt hl1
    have hstep : gradY n m f (i, ⟨l, hl⟩) = 0 := by rw [hgrad]; rfl
    simp only [gradY_apply, hl1, ↓reduceDIte] at hstep
    calc f (i, ⟨l + 1, hl1⟩) = f (i, ⟨l, hl⟩) := sub_eq_zero.mp hstep
      _ = f (i, ⟨0, Nat.zero_lt_of_lt hl⟩) := ih hl

/-- Characterization of the kernel of `grad2D`: $\nabla f = 0$ if and only if $f$ is
constant on the 2D grid. -/
theorem mem_ker_grad2D_iff (n m : ℕ) (f : EuclideanSpace ℝ (Fin n × Fin m)) :
    grad2D n m f = 0 ↔ ∀ p q : Fin n × Fin m, f p = f q := by
  constructor
  · intro h p q
    have hr : gradR n m f = 0 := by
      ext ⟨i, j⟩
      have h0 : grad2D n m f (i, j, 0) = 0 := by rw [h]; rfl
      simpa [grad2D_zero_apply] using h0
    have hy : gradY n m f = 0 := by
      ext ⟨i, j⟩
      have h1 : grad2D n m f (i, j, 1) = 0 := by rw [h]; rfl
      simpa [grad2D_one_apply] using h1
    rcases p with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
    rcases q with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
    have hn : 0 < n := Nat.zero_lt_of_lt hi₁
    have hm : 0 < m := Nat.zero_lt_of_lt hj₁
    calc f (⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩)
        = f (⟨0, hn⟩, ⟨j₁, hj₁⟩) := eq_zero_coord_fst hr i₁ hi₁ ⟨j₁, hj₁⟩
      _ = f (⟨0, hn⟩, ⟨0, hm⟩) := eq_zero_coord_snd hy ⟨0, hn⟩ j₁ hj₁
      _ = f (⟨0, hn⟩, ⟨j₂, hj₂⟩) := (eq_zero_coord_snd hy ⟨0, hn⟩ j₂ hj₂).symm
      _ = f (⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩) := (eq_zero_coord_fst hr i₂ hi₂ ⟨j₂, hj₂⟩).symm
  · intro hconst
    ext ⟨i, j, k⟩
    rw [grad2D_apply]
    split_ifs
    · rw [gradR_apply]
      split_ifs with h
      · exact sub_eq_zero.mpr (hconst _ _)
      · rfl
    · rw [gradY_apply]
      split_ifs with h
      · exact sub_eq_zero.mpr (hconst _ _)
      · rfl

/-- On any nonempty grid ($0 < n$ and $0 < m$), $\ker(A) \cap \ker(\nabla) = \{0\}$ if and only
if $A$ does not annihilate the all-ones image. -/
theorem ker_inf_ker_grad2D_eq_bot_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) :
    LinearMap.ker A.toLinearMap ⊓ LinearMap.ker (grad2DCLM n m).toLinearMap = ⊥ ↔
      A (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ≠ 0 := by
  let ones : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hones_grad : grad2D n m ones = 0 :=
    (mem_ker_grad2D_iff n m ones).mpr fun _ _ ↦ rfl
  have hones_ne : ones ≠ 0 := by
    intro h0
    have hcoord : ones (⟨0, hn⟩, ⟨0, hm⟩) = 0 := by rw [h0]; rfl
    simp [ones] at hcoord
  constructor
  · intro hbot hA1
    have hmem : ones ∈
        LinearMap.ker A.toLinearMap ⊓ LinearMap.ker (grad2DCLM n m).toLinearMap :=
      ⟨hA1, by simpa [LinearMap.mem_ker] using hones_grad⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hones_ne hmem
  · intro hA1
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hf
    have hAf : A f = 0 := hf.1
    have hconst : ∀ p q : Fin n × Fin m, f p = f q :=
      (mem_ker_grad2D_iff n m f).mp (by simpa using hf.2)
    let p₀ : Fin n × Fin m := (⟨0, hn⟩, ⟨0, hm⟩)
    have hf_eq : f = f p₀ • ones := by
      ext p
      simp [ones, hconst p p₀]
    rw [hf_eq, map_smul, smul_eq_zero] at hAf
    rcases hAf with hc | h1
    · rw [Submodule.mem_bot, hf_eq, hc, zero_smul]
    · exact (hA1 h1).elim

/-- If $\ker(A) = \{0\}$, then $\ker(A) \cap \ker(D) = \{0\}$ for every continuous linear operator
$D$. -/
theorem ker_inf_ker_eq_bot_of_ker_eq_bot
    {E F G : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    [AddCommMonoid G] [Module ℝ G] [TopologicalSpace G]
    (A : E →L[ℝ] F) (D : E →L[ℝ] G) (hA : LinearMap.ker A.toLinearMap = ⊥) :
    LinearMap.ker A.toLinearMap ⊓ LinearMap.ker D.toLinearMap = ⊥ := by
  rw [hA]
  exact bot_inf_eq _

end DiscreteOperators

/-! ### 2. Box Constraints, Projection, Normal Cones, and Shrink Bridge -/

section BoxConstraints

/-- Hyperrectangle box constraint
$\{u \in \mathbb{R}^\iota : \forall i,\, u_i \in [\alpha, \beta]\}$ in `EuclideanSpace ℝ ι`. -/
def boxSet {ι : Type*} (α β : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {u | ∀ i, u i ∈ Set.Icc α β}

/-- Definitional unfolding of `boxSet`. -/
lemma boxSet_def {ι : Type*} (α β : ℝ) :
    boxSet (ι := ι) α β = {u | ∀ i, u i ∈ Set.Icc α β} := rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
lemma mem_boxSet_iff {ι : Type*} {α β : ℝ} {u : EuclideanSpace ℝ ι} :
    u ∈ boxSet α β ↔ ∀ i, u i ∈ Set.Icc α β := Iff.rfl

/-- Every box set `boxSet α β` is convex. -/
theorem convex_boxSet {ι : Type*} (α β : ℝ) : Convex ℝ (boxSet (ι := ι) α β) := by
  intro u hu v hv a b ha hb hab i
  exact convex_Icc α β (hu i) (hv i) ha hb hab

/-- Every box set `boxSet α β` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_boxSet {ι : Type*} (α β : ℝ) : IsClosed (boxSet (ι := ι) α β) := by
  have heq : boxSet (ι := ι) α β = ⋂ i : ι, {u : EuclideanSpace ℝ ι | u i ∈ Set.Icc α β} := by
    ext u
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)

/-- Every box set `boxSet α β` over a finite index type `ι` is compact in
`EuclideanSpace ℝ ι`. -/
theorem isCompact_boxSet {ι : Type*} [Finite ι] (α β : ℝ) :
    IsCompact (boxSet (ι := ι) α β) := by
  cases nonempty_fintype ι
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ ι)
    (Real.sqrt (Fintype.card ι) * max |α| |β|)).of_isClosed_subset (isClosed_boxSet α β) ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg u) (by positivity),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : ι, (u i) ^ 2
      ≤ ∑ _i : ι, (max |α| |β|) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hle : |u i| ≤ max |α| |β| := by
          rcases le_total (u i) 0 with h | h
          · rw [abs_of_nonpos h]
            exact (neg_le_neg (hu i).1).trans ((neg_le_abs α).trans (le_max_left _ _))
          · rw [abs_of_nonneg h]
            exact (hu i).2.trans ((le_abs_self β).trans (le_max_right _ _))
        rw [← sq_abs (u i)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hle
    _ = Fintype.card ι * (max |α| |β|) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On any nonempty index type `ι`, `boxSet α β` is nonempty if and only if
$\alpha \le \beta$. -/
theorem nonempty_boxSet_iff {ι : Type*} [Nonempty ι] {α β : ℝ} :
    (boxSet (ι := ι) α β).Nonempty ↔ α ≤ β := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hu i).1.trans (hu i).2
  · intro hαβ
    exact ⟨WithLp.toLp 2 fun _ ↦ α, fun _ ↦ ⟨le_rfl, hαβ⟩⟩

/-- Coordinatewise box projection $\min(\max(u_i, \alpha), \beta)$ on `EuclideanSpace ℝ ι`. -/
def boxProj {ι : Type*} (α β : ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ min (max (u i) α) β

/-- Definitional unfolding of `boxProj`. -/
lemma boxProj_def {ι : Type*} (α β : ℝ) (u : EuclideanSpace ℝ ι) :
    boxProj α β u = WithLp.toLp 2 fun i ↦ min (max (u i) α) β := rfl

/-- Coordinate evaluation of `boxProj`. -/
@[simp, grind =]
lemma boxProj_apply {ι : Type*} (α β : ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    boxProj α β u i = min (max (u i) α) β := rfl

/-- When $\alpha \le \beta$, `boxProj` agrees coordinatewise with
`AugmentedLagrangian.clampBox`. -/
theorem boxProj_eq_clampBox {ι : Type*} {α β : ℝ} (hαβ : α ≤ β) (u : EuclideanSpace ℝ ι) :
    boxProj α β u =
      WithLp.toLp 2 (AugmentedLagrangian.clampBox (fun _ ↦ α) (fun _ ↦ β) (WithLp.ofLp u)) := by
  rw [boxProj_def]
  congr 1
  funext i
  rw [AugmentedLagrangian.clampBox_apply]
  rcases le_total (u i) α with h1 | h1
  · rw [max_eq_right h1, min_eq_left hαβ, min_eq_right (h1.trans hαβ), max_eq_left h1]
  · rcases le_total (u i) β with h2 | h2
    · rw [max_eq_left h1, min_eq_left h2, min_eq_right h2, max_eq_right h1]
    · rw [max_eq_left h1, min_eq_right h2, min_eq_left h2, max_eq_right hαβ]

/-- Whenever $\alpha \le \beta$, `boxProj α β u` lies in `boxSet α β`. -/
theorem boxProj_mem_boxSet {ι : Type*} {α β : ℝ} (hαβ : α ≤ β) (u : EuclideanSpace ℝ ι) :
    boxProj α β u ∈ boxSet α β := by
  rw [boxProj_eq_clampBox hαβ]
  intro i
  exact ⟨(AugmentedLagrangian.clampBox_mem_Icc (fun _ ↦ hαβ) (WithLp.ofLp u)).1 i,
    (AugmentedLagrangian.clampBox_mem_Icc (fun _ ↦ hαβ) (WithLp.ofLp u)).2 i⟩

/-- Every point inside `boxSet α β` is fixed by `boxProj α β`. -/
@[simp]
theorem boxProj_eq_self {ι : Type*} {α β : ℝ} {u : EuclideanSpace ℝ ι} (hu : u ∈ boxSet α β) :
    boxProj α β u = u := by
  ext i
  rw [boxProj_apply, max_eq_left (hu i).1, min_eq_left (hu i).2]

/-- Idempotence of `boxProj` whenever $\alpha \le \beta$. -/
theorem boxProj_idem {ι : Type*} {α β : ℝ} (hαβ : α ≤ β) (u : EuclideanSpace ℝ ι) :
    boxProj α β (boxProj α β u) = boxProj α β u :=
  boxProj_eq_self (boxProj_mem_boxSet hαβ u)

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;>
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- Non-expansiveness of `boxProj` in the Euclidean norm. -/
theorem norm_boxProj_sub_le {ι : Type*} [Fintype ι] (α β : ℝ) (u v : EuclideanSpace ℝ ι) :
    ‖boxProj α β u - boxProj α β v‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, boxProj_apply]
  rw [← sq_abs (min (max (u i) α) β - min (max (v i) α) β), ← sq_abs (u i - v i)]
  have h1 := (abs_min_sub_min_le (max (u i) α) (max (v i) α) β).trans
    (abs_max_sub_max_le (u i) (v i) α)
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h1

/-- `boxProj α β` is 1-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_boxProj {ι : Type*} [Fintype ι] (α β : ℝ) :
    LipschitzWith 1 (boxProj (ι := ι) α β) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_boxProj_sub_le α β u v

/-- Continuity of `boxProj α β` on `EuclideanSpace ℝ ι`. -/
@[continuity, fun_prop]
theorem continuous_boxProj {ι : Type*} (α β : ℝ) :
    Continuous (boxProj (ι := ι) α β) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).max continuous_const).min continuous_const)

private lemma mem_boxSet_iff_ofLp {ι : Type*} {α β : ℝ} {r : EuclideanSpace ℝ ι} :
    r ∈ boxSet α β ↔ WithLp.ofLp r ∈ Set.Icc (fun _ : ι ↦ α) (fun _ ↦ β) :=
  ⟨fun hr ↦ ⟨fun i ↦ (hr i).1, fun i ↦ (hr i).2⟩, fun hr i ↦ ⟨hr.1 i, hr.2 i⟩⟩

private lemma eq_boxProj_iff_ofLp {ι : Type*} {α β : ℝ} (hαβ : α ≤ β)
    {u p : EuclideanSpace ℝ ι} :
    p = boxProj α β u ↔
      WithLp.ofLp p = AugmentedLagrangian.clampBox (fun _ ↦ α) (fun _ ↦ β) (WithLp.ofLp u) := by
  rw [boxProj_eq_clampBox hαβ]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ PiLp.ext (congrFun h)⟩

/-- Variational inequality characterization of `boxProj`: for $\alpha \le \beta$,
$p = \mathrm{boxProj}(\alpha, \beta, u)$ iff $p \in [\alpha, \beta]^\iota$ and
$0 \le \langle p - u, q - p \rangle$ for all $q \in [\alpha, \beta]^\iota$. -/
theorem eq_boxProj_iff_var {ι : Type*} [Fintype ι] {α β : ℝ} (hαβ : α ≤ β)
    (u p : EuclideanSpace ℝ ι) :
    p = boxProj α β u ↔ p ∈ boxSet α β ∧ ∀ q ∈ boxSet α β, 0 ≤ ⟪p - u, q - p⟫_ℝ := by
  have hclamp := AugmentedLagrangian.eq_clampBox_iff (fun _ : ι ↦ hαβ)
    (WithLp.ofLp u) (WithLp.ofLp p)
  have hdot : ∀ q : EuclideanSpace ℝ ι,
      ⟪p - u, q - p⟫_ℝ = (WithLp.ofLp p - WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp q - WithLp.ofLp p) := by
    intro q
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  rw [eq_boxProj_iff_ofLp hαβ, hclamp, mem_boxSet_iff_ofLp]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · rw [hdot q]
    exact h (WithLp.ofLp q) (mem_boxSet_iff_ofLp.mp hq)
  · simpa [hdot (WithLp.toLp 2 q)] using h (WithLp.toLp 2 q) (mem_boxSet_iff_ofLp.mpr hq)

/-- Minimum squared Euclidean distance characterization of `boxProj`. -/
theorem isMinOn_norm_sq_iff_eq_boxProj {ι : Type*} [Fintype ι] {α β : ℝ} (hαβ : α ≤ β)
    (u p : EuclideanSpace ℝ ι) :
    (p ∈ boxSet α β ∧ IsMinOn (fun q ↦ ‖q - u‖ ^ 2) (boxSet α β) p) ↔ p = boxProj α β u := by
  have hclamp := AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff (fun _ : ι ↦ hαβ)
    (WithLp.ofLp u) (WithLp.ofLp p)
  have hsq : ∀ q : EuclideanSpace ℝ ι,
      ‖q - u‖ ^ 2 = (WithLp.ofLp q - WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp q - WithLp.ofLp u) := by
    intro q
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [eq_boxProj_iff_ofLp hαβ, ← hclamp, mem_boxSet_iff_ofLp]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have hle : ‖p - u‖ ^ 2 ≤ ‖WithLp.toLp 2 q - u‖ ^ 2 :=
      h (mem_boxSet_iff_ofLp.mpr hq)
    simpa only [Set.mem_ofPred_eq, hsq p, hsq (WithLp.toLp 2 q)] using hle
  · have hle : (WithLp.ofLp p - WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp p - WithLp.ofLp u) ≤
        (WithLp.ofLp q - WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp q - WithLp.ofLp u) :=
      h (mem_boxSet_iff_ofLp.mp hq)
    simpa only [Set.mem_ofPred_eq, ← hsq p, ← hsq q] using hle

/-- Characterization of normal vectors in `VariationalAnalysis.frechetNormalCone` of
`boxSet α β` via the Riesz dual `InnerProductSpace.toDual`. -/
theorem innerSL_mem_frechetNormalCone_boxSet_iff {ι : Type*} [Fintype ι]
    {α β : ℝ} {u ν : EuclideanSpace ℝ ι} :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) ν ∈
        VariationalAnalysis.frechetNormalCone (boxSet α β) u ↔
      u ∈ boxSet α β ∧ ∀ q ∈ boxSet α β, ⟪ν, q - u⟫_ℝ ≤ 0 := by
  constructor
  · intro h
    have hu : u ∈ boxSet α β := h.1
    exact ⟨hu, fun q hq ↦ (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
      (convex_boxSet α β) hu).mp h q hq⟩
  · rintro ⟨hu, h⟩
    exact (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
      (convex_boxSet α β) hu).mpr h

/-- Fixed-point normal-cone equivalence for `boxProj`: when $\alpha \le \beta$,
$\mathrm{boxProj}(\alpha, \beta, u + \nu) = u$ iff $\nu$ induces a vector in
`VariationalAnalysis.frechetNormalCone (boxSet α β) u`. -/
theorem boxProj_add_eq_self_iff_mem_frechetNormalCone {ι : Type*} [Fintype ι] {α β : ℝ}
    (hαβ : α ≤ β) (u ν : EuclideanSpace ℝ ι) :
    boxProj α β (u + ν) = u ↔
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) ν ∈
        VariationalAnalysis.frechetNormalCone (boxSet α β) u := by
  rw [eq_comm, eq_boxProj_iff_var hαβ (u + ν) u, innerSL_mem_frechetNormalCone_boxSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
  have hsub : u - (u + ν) = -ν := by abel
  rw [hsub, inner_neg_left, neg_nonneg]

/-- Sequential closure of normal vectors to `boxSet α β`: if $u_k \to u^*$ and
$\nu_k \to \nu^*$ with $\nu_k \in N_{[\alpha,\beta]^\iota}(u_k)$ for all $k$, then
$\nu^* \in N_{[\alpha,\beta]^\iota}(u^*)$. -/
theorem tendsto_boxSet_normal_of_tendsto {ι : Type*} [Fintype ι] {α β : ℝ}
    {u ν : ℕ → EuclideanSpace ℝ ι} {uStar νStar : EuclideanSpace ℝ ι}
    (hu : Filter.Tendsto u Filter.atTop (nhds uStar))
    (hν : Filter.Tendsto ν Filter.atTop (nhds νStar))
    (hmem : ∀ k, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (ν k) ∈
      VariationalAnalysis.frechetNormalCone (boxSet α β) (u k)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) νStar ∈
      VariationalAnalysis.frechetNormalCone (boxSet α β) uStar := by
  have huStar : uStar ∈ boxSet α β :=
    (isClosed_boxSet α β).mem_of_tendsto hu (Filter.Eventually.of_forall fun k ↦ (hmem k).1)
  have hdual :
      Filter.Tendsto (fun k ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (ν k))
        Filter.atTop (nhds (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) νStar)) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).continuous.tendsto _).comp hν
  have hlim :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) νStar ∈
        VariationalAnalysis.limitingNormalCone (boxSet α β) uStar :=
    ⟨u, fun k ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (ν k), hmem, hu, hdual⟩
  rwa [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
    (convex_boxSet α β) huStar] at hlim

/-- Coordinatewise sign-magnitude formula matching the paper's `shrink(x, μ)` operator for
`EuclideanSpace.softThreshold` when $0 \le \mu$. -/
theorem softThreshold_apply_eq_sign_mul_max {ι : Type*} {μ : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    EuclideanSpace.softThreshold μ x i = Real.sign (x i) * max (|x i| - μ) 0 := by
  rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_eq_sign_mul_max hμ]

/-- Global proximal $\ell_1$ optimality of `EuclideanSpace.softThreshold` stated directly with
`EuclideanSpace.l1Norm`. -/
theorem isMinOn_l1Norm_proximal_softThreshold {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ ι) :
    IsMinOn (fun θ : EuclideanSpace ℝ ι ↦ (1 / 2) * ‖y - θ‖ ^ 2 + μ * EuclideanSpace.l1Norm θ)
      Set.univ (EuclideanSpace.softThreshold μ y) := by
  simpa [EuclideanSpace.l1Norm_def] using EuclideanSpace.isMinOn_proximal_softThreshold hμ y

/-- Unique global optimality characterization of `EuclideanSpace.softThreshold` for the
$\ell_1$-penalized proximal objective using `EuclideanSpace.l1Norm`. -/
theorem proximal_l1Norm_le_forall_iff_eq_softThreshold {ι : Type*} [Fintype ι] {μ : ℝ}
    (hμ : 0 ≤ μ) (y θ : EuclideanSpace ℝ ι) :
    (∀ θ' : EuclideanSpace ℝ ι,
        (1 / 2) * ‖y - θ‖ ^ 2 + μ * EuclideanSpace.l1Norm θ ≤
          (1 / 2) * ‖y - θ'‖ ^ 2 + μ * EuclideanSpace.l1Norm θ') ↔
      θ = EuclideanSpace.softThreshold μ y := by
  simpa [EuclideanSpace.l1Norm_def] using
    EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hμ y θ

end BoxConstraints

/-! ### 3. Paper Objective Functionals -/

section Objectives

/-- Unconstrained anisotropic Total Variation Minimization (TVmin) objective
$\|\nabla u\|_1 + \frac{\lambda}{2} \|Au - d\|_2^2$. -/
noncomputable def tvObj {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) : ℝ :=
  EuclideanSpace.l1Norm (grad2D n m u) + (lam / 2) * ‖A u - d‖ ^ 2

/-- Definitional unfolding of `tvObj`. -/
lemma tvObj_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    tvObj A d lam u = EuclideanSpace.l1Norm (grad2D n m u) + (lam / 2) * ‖A u - d‖ ^ 2 := rfl

/-- Box-constrained TVmin objective in `EReal` using `VariationalAnalysis.charIndicator`. -/
noncomputable def constrainedTVObj {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) : EReal :=
  (tvObj A d lam u : EReal) + VariationalAnalysis.charIndicator (boxSet α β) u

/-- Definitional unfolding of `constrainedTVObj`. -/
lemma constrainedTVObj_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    constrainedTVObj A d lam α β u =
      (tvObj A d lam u : EReal) + VariationalAnalysis.charIndicator (boxSet α β) u := rfl

/-- Inside the box constraint, `constrainedTVObj` equals `(tvObj A d lam u : EReal)`. -/
@[simp, grind =]
lemma constrainedTVObj_of_mem {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∈ boxSet α β) :
    constrainedTVObj A d lam α β u = (tvObj A d lam u : EReal) := by
  rw [constrainedTVObj_def, VariationalAnalysis.charIndicator_of_mem hu, add_zero]

/-- Outside the box constraint, `constrainedTVObj` equals `⊤`. -/
@[simp, grind =]
lemma constrainedTVObj_of_notMem {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∉ boxSet α β) :
    constrainedTVObj A d lam α β u = ⊤ := by
  rw [constrainedTVObj_def, VariationalAnalysis.charIndicator_of_notMem hu,
    EReal.coe_add_top]

/-- `constrainedTVObj` never takes the value `⊥`. -/
@[simp]
lemma constrainedTVObj_ne_bot {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    constrainedTVObj A d lam α β u ≠ ⊥ := by
  by_cases hu : u ∈ boxSet α β
  · simp [hu, EReal.coe_ne_bot]
  · simp [hu]

/-- Anisotropic $L_1 / L_2$ gradient regularizer $\|\nabla u\|_1 / \|\nabla u\|_2$ (taking value
$0$ when $\nabla u = 0$ by totalized real division). -/
noncomputable def l1L2Reg {n m : ℕ} (u : EuclideanSpace ℝ (Fin n × Fin m)) : ℝ :=
  EuclideanSpace.l1Norm (grad2D n m u) / ‖grad2D n m u‖

/-- Definitional unfolding of `l1L2Reg`. -/
lemma l1L2Reg_def {n m : ℕ} (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2Reg u = EuclideanSpace.l1Norm (grad2D n m u) / ‖grad2D n m u‖ := rfl

/-- `l1L2Reg` vanishes at $0$. -/
@[simp, grind =]
lemma l1L2Reg_zero {n m : ℕ} :
    l1L2Reg (0 : EuclideanSpace ℝ (Fin n × Fin m)) = 0 := by
  simp [l1L2Reg_def]

/-- `l1L2Reg` is even under negation. -/
@[simp, grind =]
lemma l1L2Reg_neg {n m : ℕ} (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2Reg (-u) = l1L2Reg u := by
  simp [l1L2Reg_def]

/-- Unconstrained $L_1 / L_2$ objective
$\|\nabla u\|_1 / \|\nabla u\|_2 + \frac{\lambda}{2} \|Au - d\|_2^2$. -/
noncomputable def l1L2Obj {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) : ℝ :=
  l1L2Reg u + (lam / 2) * ‖A u - d‖ ^ 2

/-- Definitional unfolding of `l1L2Obj`. -/
lemma l1L2Obj_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2Obj A d lam u = l1L2Reg u + (lam / 2) * ‖A u - d‖ ^ 2 := rfl

/-- Box-constrained $L_1 / L_2$ objective in `EReal` using `VariationalAnalysis.charIndicator`. -/
noncomputable def constrainedL1L2Obj {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) : EReal :=
  (l1L2Obj A d lam u : EReal) + VariationalAnalysis.charIndicator (boxSet α β) u

/-- Definitional unfolding of `constrainedL1L2Obj`. -/
lemma constrainedL1L2Obj_def {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    constrainedL1L2Obj A d lam α β u =
      (l1L2Obj A d lam u : EReal) + VariationalAnalysis.charIndicator (boxSet α β) u := rfl

/-- Inside the box constraint, `constrainedL1L2Obj` equals `(l1L2Obj A d lam u : EReal)`.
-/
@[simp, grind =]
lemma constrainedL1L2Obj_of_mem {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∈ boxSet α β) :
    constrainedL1L2Obj A d lam α β u = (l1L2Obj A d lam u : EReal) := by
  rw [constrainedL1L2Obj_def, VariationalAnalysis.charIndicator_of_mem hu, add_zero]

/-- Outside the box constraint, `constrainedL1L2Obj` equals `⊤`. -/
@[simp, grind =]
lemma constrainedL1L2Obj_of_notMem {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∉ boxSet α β) :
    constrainedL1L2Obj A d lam α β u = ⊤ := by
  rw [constrainedL1L2Obj_def, VariationalAnalysis.charIndicator_of_notMem hu,
    EReal.coe_add_top]

/-- `constrainedL1L2Obj` never takes the value `⊥`. -/
@[simp]
lemma constrainedL1L2Obj_ne_bot {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    constrainedL1L2Obj A d lam α β u ≠ ⊥ := by
  by_cases hu : u ∈ boxSet α β
  · simp [hu, EReal.coe_ne_bot]
  · simp [hu]

/-- Composition of `EuclideanSpace.l1Norm` with any real linear map is convex on `Set.univ`. -/
theorem convexOn_l1Norm_comp {E ι L : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    [FunLike L E (EuclideanSpace ℝ ι)] [LinearMapClass L ℝ E (EuclideanSpace ℝ ι)]
    (f : L) :
    ConvexOn ℝ Set.univ (fun u ↦ EuclideanSpace.l1Norm (f u)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, EuclideanSpace.l1Norm_def, map_add, map_smul, PiLp.add_apply,
    PiLp.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |a * (f u) i + b * (f v) i|
      ≤ |a * (f u) i| + |b * (f v) i| := abs_add_le _ _
    _ = a * |(f u) i| + b * |(f v) i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Half squared residual norm $u \mapsto \frac{1}{2} \|Au - d\|^2$ is convex on `Set.univ`
for any real linear map $A$. -/
theorem convexOn_half_norm_sq_sub {E F L : Type*} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [FunLike L E F] [LinearMapClass L ℝ E F]
    (A : L) (d : F) :
    ConvexOn ℝ Set.univ (fun u ↦ (1 / 2 : ℝ) * ‖A u - d‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have haff : A (a • u + b • v) - d = a • (A u - d) + b • (A v - d) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc a • A u + b • A v - d
        = a • A u + b • A v - (a + b) • d := by rw [hab, one_smul]
      _ = (a • A u - a • d) + (b • A v - b • d) := by rw [add_smul]; abel
  have hnorm : ‖A (a • u + b • v) - d‖ ≤ a * ‖A u - d‖ + b * ‖A v - d‖ := by
    simpa only [haff, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • (A u - d)) (b • (A v - d))
  have hsq : ‖A (a • u + b • v) - d‖ ^ 2 ≤ (a * ‖A u - d‖ + b * ‖A v - d‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hdiff : a * ‖A u - d‖ ^ 2 + b * ‖A v - d‖ ^ 2 - (a * ‖A u - d‖ + b * ‖A v - d‖) ^ 2 =
      a * b * (‖A u - d‖ - ‖A v - d‖) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (‖A u - d‖ - ‖A v - d‖)]

/-- For $0 \le \lambda$, `tvObj A d lam` is convex on `Set.univ`. -/
theorem convexOn_tvObj {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (tvObj A d lam) := by
  have heq : tvObj A d lam = fun u ↦
      EuclideanSpace.l1Norm (grad2D n m u) + lam * ((1 / 2 : ℝ) * ‖A u - d‖ ^ 2) := by
    ext u; rw [tvObj_def]; ring
  rw [heq]
  exact (convexOn_l1Norm_comp (grad2D n m)).add ((convexOn_half_norm_sq_sub A d).smul hlam)

/-- For $0 \le \lambda$, the real epigraph of `constrainedTVObj A d lam α β` is
convex. -/
theorem convex_epigraph_constrainedTVObj {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {lam : ℝ}
    (hlam : 0 ≤ lam) (α β : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n × Fin m) × ℝ |
      constrainedTVObj A d lam α β p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨u, r⟩ hu ⟨v, s⟩ hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hu hv ⊢
  have hu_mem : u ∈ boxSet α β := by
    by_contra hnot
    rw [constrainedTVObj_of_notMem _ _ _ _ _ hnot, top_le_iff] at hu
    exact EReal.coe_ne_top r hu
  have hv_mem : v ∈ boxSet α β := by
    by_contra hnot
    rw [constrainedTVObj_of_notMem _ _ _ _ _ hnot, top_le_iff] at hv
    exact EReal.coe_ne_top s hv
  rw [constrainedTVObj_of_mem _ _ _ _ _ hu_mem, EReal.coe_le_coe_iff] at hu
  rw [constrainedTVObj_of_mem _ _ _ _ _ hv_mem, EReal.coe_le_coe_iff] at hv
  rw [constrainedTVObj_of_mem _ _ _ _ _ (convex_boxSet α β hu_mem hv_mem ha hb hab),
    EReal.coe_le_coe_iff]
  have hconv := (convexOn_tvObj A d hlam).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb))

private lemma isMinOn_iff_univ_add_charIndicator {ι : Type*}
    (f : EuclideanSpace ℝ ι → ℝ) (α β : ℝ) {u : EuclideanSpace ℝ ι} (hu : u ∈ boxSet α β) :
    IsMinOn f (boxSet α β) u ↔
      IsMinOn (fun v ↦ (f v : EReal) + VariationalAnalysis.charIndicator (boxSet α β) v)
        Set.univ u := by
  constructor
  · intro hmin v _
    by_cases hv : v ∈ boxSet α β
    · simpa [hu, hv, EReal.coe_le_coe_iff] using hmin hv
    · simp [hv]
  · intro hmin v hv
    simpa [hu, hv, EReal.coe_le_coe_iff] using hmin (Set.mem_univ v)

/-- Constrained minimization of `tvObj` over `boxSet α β` is equivalent to
unconstrained minimization of `constrainedTVObj` on `Set.univ` at any feasible
point. -/
theorem isMinOn_tvObj_iff_univ {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∈ boxSet α β) :
    IsMinOn (tvObj A d lam) (boxSet α β) u ↔
      IsMinOn (constrainedTVObj A d lam α β) Set.univ u :=
  isMinOn_iff_univ_add_charIndicator (tvObj A d lam) α β hu

/-- Whenever $\nabla u \ne 0$, $\|\nabla u\|_1 / \|\nabla u\|_2 \ge 1$. -/
theorem one_le_l1L2Reg_of_ne_zero {n m : ℕ} {u : EuclideanSpace ℝ (Fin n × Fin m)}
    (hu : grad2D n m u ≠ 0) :
    1 ≤ l1L2Reg u := by
  have hnorm : 0 < ‖grad2D n m u‖ := norm_pos_iff.mpr hu
  rw [l1L2Reg_def, one_le_div hnorm]
  exact EuclideanSpace.norm_le_l1Norm _

/-- Exact zero characterization for `l1L2Reg`: `l1L2Reg u = 0` iff $\nabla u = 0$. -/
theorem l1L2Reg_eq_zero_iff {n m : ℕ} (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2Reg u = 0 ↔ grad2D n m u = 0 := by
  constructor
  · intro h0
    by_contra hne
    linarith [one_le_l1L2Reg_of_ne_zero hne]
  · intro h0
    rw [l1L2Reg_def, h0, norm_zero, div_zero]

/-- Unconditional upper bound $\|\nabla u\|_1 / \|\nabla u\|_2 \le \sqrt{2 n m}$ via
Cauchy–Schwarz. -/
theorem l1L2Reg_le_sqrt_card {n m : ℕ} (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2Reg u ≤ Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) := by
  by_cases hu : grad2D n m u = 0
  · rw [l1L2Reg_def, hu, norm_zero, div_zero]
    exact Real.sqrt_nonneg _
  · rw [l1L2Reg_def, div_le_iff₀ (norm_pos_iff.mpr hu)]
    exact EuclideanSpace.l1Norm_le_sqrt_card_mul_norm _

/-- Nonzero scalar invariance of `l1L2Reg`: for $c \ne 0$,
`l1L2Reg (c • u) = l1L2Reg u`. -/
theorem l1L2Reg_smul {n m : ℕ} {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    l1L2Reg (c • u) = l1L2Reg u := by
  rw [l1L2Reg_def, l1L2Reg_def, map_smul, EuclideanSpace.l1Norm_smul, norm_smul,
    Real.norm_eq_abs]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- Nonnegativity of `l1L2Reg`. -/
theorem nonneg_l1L2Reg {n m : ℕ} (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    0 ≤ l1L2Reg u :=
  div_nonneg (EuclideanSpace.l1Norm_nonneg _) (norm_nonneg _)

/-- For $0 \le \lambda$, `l1L2Obj A d lam u` is nonnegative. -/
theorem nonneg_l1L2Obj {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    0 ≤ l1L2Obj A d lam u := by
  rw [l1L2Obj_def]
  exact add_nonneg (nonneg_l1L2Reg u) (mul_nonneg (div_nonneg hlam (by norm_num)) (sq_nonneg _))

/-- Constrained minimization of `l1L2Obj` over `boxSet α β` is equivalent
to unconstrained minimization of `constrainedL1L2Obj` on `Set.univ` at any feasible
point. -/
theorem isMinOn_l1L2Obj_iff_univ {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam α β : ℝ)
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∈ boxSet α β) :
    IsMinOn (l1L2Obj A d lam) (boxSet α β) u ↔
      IsMinOn (constrainedL1L2Obj A d lam α β) Set.univ u :=
  isMinOn_iff_univ_add_charIndicator (l1L2Obj A d lam) α β hu

end Objectives

end Papers.arxiv_2303_08292
