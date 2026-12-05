module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Quadratic Matrix Forms, Variational Optimality, Quasi-Fejér Contraction, and Dual Cones

This module develops the foundational quadratic matrix norm, first-order variational optimality,
quasi-Fejér contraction, and dual cone projection machinery under standard Lean axioms for
`arXiv:2305.03922v1`:

- **Quadratic matrix forms and symmetric polarization**: `quadForm`, `quadNorm`, four-point and
  three-point polarization identities, positive-(semi)definite characterizations, and spectral norm
  equivalence `exists_pos_norm_sq_bounds_quadForm` on `EuclideanSpace ℝ I`.
- **First-order variational optimality and subproblem solvability**: first-order directional
  optimality characterization `isMinOn_add_iff_variational` for `θ + f` on convex sets, gradient
  and convexity of the quadratic-regularized penalty-proximal term `quadRegTerm`, and coercive
  existence and uniqueness `existsUnique_quadRegMinOn` for closed proper convex objectives.
- **Quasi-Fejér convergence and weighted matrix contraction**: strong cluster-point convergence
  `quasiFejer_isBounded_and_tendsto_of_clusterPt` for `Optimization.IsQuasiFejerMonotone`,
  `M`-weighted quasi-Fejér monotonicity `IsMetricQuasiFejer`, and the reusable contraction engine
  `tendsto_of_metric_fejer_contraction`.
- **Dual cones and Euclidean projection**: equality dual space `eqDualCone`, nonnegative dual
  orthant `ineqDualCone`, and nearest-point Euclidean projection `projDualCone` with variational
  characterization and closed-form specializations.

## Main declarations

- `Papers.arxiv_2305_03922.quadForm`, `Papers.arxiv_2305_03922.quadNorm`,
  `Papers.arxiv_2305_03922.quadForm_polarization_four`,
  `Papers.arxiv_2305_03922.quadForm_polarization_three`,
  `Papers.arxiv_2305_03922.exists_pos_norm_sq_bounds_quadForm`.
- `Papers.arxiv_2305_03922.isMinOn_add_iff_variational`,
  `Papers.arxiv_2305_03922.quadRegTerm`,
  `Papers.arxiv_2305_03922.gradient_quadRegTerm`,
  `Papers.arxiv_2305_03922.isMinOn_add_quadRegTerm_iff`,
  `Papers.arxiv_2305_03922.existsUnique_quadRegMinOn`.
- `Papers.arxiv_2305_03922.quasiFejer_isBounded_and_tendsto_of_clusterPt`,
  `Papers.arxiv_2305_03922.IsMetricQuasiFejer`,
  `Papers.arxiv_2305_03922.tendsto_of_metric_fejer_contraction`.
- `Papers.arxiv_2305_03922.eqDualCone`, `Papers.arxiv_2305_03922.ineqDualCone`,
  `Papers.arxiv_2305_03922.projDualCone`,
  `Papers.arxiv_2305_03922.projDualCone_eqDualCone`,
  `Papers.arxiv_2305_03922.projDualCone_ineqDualCone_apply`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`):
- `\label{lem2.1}`: `isMinOn_add_iff_variational`, `isMinOn_add_quadRegTerm_iff`, and subproblem
  well-posedness `existsUnique_quadRegMinOn`.
- `\label{plusdef1}`, `\label{pluslem1}`: `Optimization.IsQuasiFejerMonotone`,
  `quasiFejer_isBounded_and_tendsto_of_clusterPt`, `quasiFejer_tendsto_of_subseq`, weighted matrix
  counterparts `IsMetricQuasiFejer`, `IsMetricQuasiFejer.tendsto_of_clusterPt`,
  `IsMetricQuasiFejer.tendsto_of_subseq`, and `tendsto_of_metric_fejer_contraction`.
- `\label{3.7}` (and four-point polarization): `quadForm_polarization_four`,
  `quadForm_polarization_three`, `dotProduct_mulVec_symm`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_03922

/-! ### 1. Symmetric and Positive-Definite Quadratic Matrix Forms -/

section QuadForm

variable {I : Type*} [Fintype I]

/-- Quadratic form `vᵀ M v = dotProduct v (M.mulVec v)` associated with a matrix `M`. -/
def quadForm (M : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  dotProduct v (M.mulVec v)

/-- Matrix-weighted seminorm `√(vᵀ M v)` associated with `M`. -/
noncomputable def quadNorm (M : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  Real.sqrt (quadForm M v)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def (M : Matrix I I ℝ) (v : I → ℝ) :
    quadForm M v = dotProduct v (M.mulVec v) :=
  rfl

/-- Definitional unfolding of `quadNorm`. -/
theorem quadNorm_def (M : Matrix I I ℝ) (v : I → ℝ) :
    quadNorm M v = Real.sqrt (quadForm M v) :=
  rfl

@[simp, grind =]
theorem quadForm_zero (M : Matrix I I ℝ) : quadForm M 0 = 0 := by
  simp [quadForm_def]

@[simp, grind =]
theorem quadForm_zero_matrix (v : I → ℝ) : quadForm (0 : Matrix I I ℝ) v = 0 := by
  simp [quadForm_def]

@[simp, grind =]
theorem quadForm_neg (M : Matrix I I ℝ) (v : I → ℝ) : quadForm M (-v) = quadForm M v := by
  simp [quadForm_def, mulVec_neg]

/-- Quadratic homogeneity `quadForm M (c • v) = c ^ 2 * quadForm M v`. -/
theorem quadForm_smul (M : Matrix I I ℝ) (c : ℝ) (v : I → ℝ) :
    quadForm M (c • v) = c ^ 2 * quadForm M v := by
  simp only [quadForm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Reversal symmetry `quadForm M (u - v) = quadForm M (v - u)` of quadratic forms. -/
theorem quadForm_sub_rev (M : Matrix I I ℝ) (u v : I → ℝ) :
    quadForm M (u - v) = quadForm M (v - u) := by
  rw [← neg_sub v u, quadForm_neg]

/-- Additivity of `quadForm` in the matrix argument. -/
theorem quadForm_add_matrix (M N : Matrix I I ℝ) (v : I → ℝ) :
    quadForm (M + N) v = quadForm M v + quadForm N v := by
  simp [quadForm_def, add_mulVec, dotProduct_add]

/-- Scalar homogeneity of `quadForm` in the matrix argument. -/
theorem quadForm_smul_matrix (c : ℝ) (M : Matrix I I ℝ) (v : I → ℝ) :
    quadForm (c • M) v = c * quadForm M v := by
  simp [quadForm_def, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- At the identity matrix, `quadForm 1 x.ofLp` equals the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp, grind =]
theorem quadForm_one_ofLp [DecidableEq I] (x : EuclideanSpace ℝ I) :
    quadForm (1 : Matrix I I ℝ) x.ofLp = ‖x‖ ^ 2 := by
  rw [quadForm_def, one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Nonnegativity `0 ≤ quadForm M v` for any positive semidefinite matrix `M`. -/
theorem quadForm_nonneg_of_posSemidef {M : Matrix I I ℝ} (hM : M.PosSemidef) (v : I → ℝ) :
    0 ≤ quadForm M v := by
  simpa [quadForm_def] using hM.dotProduct_mulVec_nonneg v

/-- Strict positivity `0 < quadForm M v` for nonzero `v` and positive definite `M`. -/
theorem quadForm_pos_of_posDef {M : Matrix I I ℝ} (hM : M.PosDef) {v : I → ℝ} (hv : v ≠ 0) :
    0 < quadForm M v := by
  simpa [quadForm_def] using hM.dotProduct_mulVec_pos hv

/-- Vanishing characterization `quadForm M v = 0 ↔ v = 0` for positive definite `M`. -/
theorem quadForm_eq_zero_iff_of_posDef {M : Matrix I I ℝ} (hM : M.PosDef) {v : I → ℝ} :
    quadForm M v = 0 ↔ v = 0 := by
  refine ⟨fun hz ↦ ?_, fun hv ↦ hv ▸ quadForm_zero M⟩
  by_contra hv
  exact (quadForm_pos_of_posDef hM hv).ne' hz

/-- Nonnegativity of `quadNorm M v`. -/
theorem quadNorm_nonneg (M : Matrix I I ℝ) (v : I → ℝ) : 0 ≤ quadNorm M v :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem quadNorm_zero (M : Matrix I I ℝ) : quadNorm M 0 = 0 := by
  simp [quadNorm_def]

@[simp, grind =]
theorem quadNorm_neg (M : Matrix I I ℝ) (v : I → ℝ) : quadNorm M (-v) = quadNorm M v := by
  simp [quadNorm_def]

/-- Squared matrix seminorm identity `quadNorm M v ^ 2 = quadForm M v` when `M.PosSemidef`. -/
theorem sq_quadNorm_of_posSemidef {M : Matrix I I ℝ} (hM : M.PosSemidef) (v : I → ℝ) :
    quadNorm M v ^ 2 = quadForm M v :=
  Real.sq_sqrt (quadForm_nonneg_of_posSemidef hM v)

/-- Symmetry of the bilinear form `u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u)` when `M.IsSymm`. -/
theorem dotProduct_mulVec_symm {M : Matrix I I ℝ} (hM : M.IsSymm) (u v : I → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hM.eq]

/-- Expansion of `quadForm M (u - v)` for a symmetric matrix `M`. -/
theorem quadForm_sub_of_isSymm {M : Matrix I I ℝ} (hM : M.IsSymm) (u v : I → ℝ) :
    quadForm M (u - v) = quadForm M u - 2 * dotProduct u (M.mulVec v) + quadForm M v := by
  simp only [quadForm_def, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_mulVec_symm hM v u]
  ring

/-- Expansion of `quadForm M (u + v)` for a symmetric matrix `M`. -/
theorem quadForm_add_of_isSymm {M : Matrix I I ℝ} (hM : M.IsSymm) (u v : I → ℝ) :
    quadForm M (u + v) = quadForm M u + 2 * dotProduct u (M.mulVec v) + quadForm M v := by
  simp only [quadForm_def, mulVec_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_symm hM v u]
  ring

/-- Four-point polarization identity for a symmetric matrix `M`:
`(a - b)ᵀ M (c - d) = (1/2)(‖a - d‖_M^2 - ‖a - c‖_M^2) + (1/2)(‖c - b‖_M^2 - ‖d - b‖_M^2)`. -/
theorem quadForm_polarization_four {M : Matrix I I ℝ} (hM : M.IsSymm) (a b c d : I → ℝ) :
    dotProduct (a - b) (M.mulVec (c - d)) =
      (1 / 2) * (quadForm M (a - d) - quadForm M (a - c)) +
        (1 / 2) * (quadForm M (c - b) - quadForm M (d - b)) := by
  rw [quadForm_sub_of_isSymm hM a d, quadForm_sub_of_isSymm hM a c,
    quadForm_sub_of_isSymm hM c b, quadForm_sub_of_isSymm hM d b]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_mulVec_symm hM c b, dotProduct_mulVec_symm hM d b]
  ring

/-- Three-point polarization identity for a symmetric matrix `M`:
`(u - w)ᵀ M (v - w) = (1/2)(‖u - w‖_M^2 - ‖u - v‖_M^2) + (1/2) ‖v - w‖_M^2`. -/
theorem quadForm_polarization_three {M : Matrix I I ℝ} (hM : M.IsSymm) (u v w : I → ℝ) :
    dotProduct (u - w) (M.mulVec (v - w)) =
      (1 / 2) * (quadForm M (u - w) - quadForm M (u - v)) + (1 / 2) * quadForm M (v - w) := by
  have h := quadForm_polarization_four hM u w v w
  simpa only [sub_self, quadForm_zero, sub_zero] using h

/-- Inner-product representation `⟪u, Matrix.toEuclideanLin M v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)`. -/
theorem inner_toEuclideanLin_right [DecidableEq I] {J : Type*} [Fintype J]
    (M : Matrix J I ℝ) (u : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ I) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℝ = dotProduct u.ofLp (M.mulVec v.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Adjoint identity `⟪Matrix.toEuclideanLin A x, lam⟫_ℝ = ⟪x, Matrix.toEuclideanLin Aᵀ lam⟫_ℝ`
between `Matrix.toEuclideanLin A` and `Matrix.toEuclideanLin Aᵀ`. -/
theorem inner_toEuclideanLin_transpose {J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix J I ℝ) (x : EuclideanSpace ℝ I) (lam : EuclideanSpace ℝ J) :
    ⟪Matrix.toEuclideanLin A x, lam⟫_ℝ = ⟪x, Matrix.toEuclideanLin Aᵀ lam⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_right, inner_toEuclideanLin_right,
    dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma continuous_sum_aux {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `x ↦ quadForm M x.ofLp` on `EuclideanSpace ℝ I`. -/
theorem continuous_quadForm_ofLp (M : Matrix I I ℝ) :
    Continuous (fun x : EuclideanSpace ℝ I ↦ quadForm M x.ofLp) := by
  have heq : (fun x : EuclideanSpace ℝ I ↦ quadForm M x.ofLp) =
      fun x ↦ ∑ i : I, x.ofLp i * ∑ j : I, M i j * x.ofLp j := by
    ext x
    simp [quadForm_def, dotProduct, mulVec]
  rw [heq]
  exact continuous_sum_aux _ _ fun i _ ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      (continuous_sum_aux _ _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))

/-- Equivalence between `quadForm M x.ofLp` and `‖x‖ ^ 2` on `EuclideanSpace ℝ I` for any
positive definite matrix `M : Matrix I I ℝ`. -/
theorem exists_pos_norm_sq_bounds_quadForm {M : Matrix I I ℝ} (hM : M.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ I,
      c₁ * ‖x‖ ^ 2 ≤ quadForm M x.ofLp ∧ quadForm M x.ofLp ≤ c₂ * ‖x‖ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty I with hEmpty | ⟨⟨i₀⟩⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  · set S : Set (EuclideanSpace ℝ I) := Metric.sphere 0 1
    set q : EuclideanSpace ℝ I → ℝ := fun x ↦ quadForm M x.ofLp
    have hS_comp : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ I) 1
    let e₀ : EuclideanSpace ℝ I := PiLp.single 2 i₀ 1
    have he₀ : e₀ ∈ S := by
      simp [S, e₀, PiLp.norm_single]
    have hS_ne : S.Nonempty := ⟨e₀, he₀⟩
    have hq_cont : ContinuousOn q S := (continuous_quadForm_ofLp M).continuousOn
    obtain ⟨xMin, hxMin_S, hxMin⟩ := hS_comp.exists_isMinOn hS_ne hq_cont
    obtain ⟨xMax, hxMax_S, hxMax⟩ := hS_comp.exists_isMaxOn hS_ne hq_cont
    have hxMin_norm : ‖xMin‖ = 1 := by simpa [S] using hxMin_S
    have hxMin_ne : xMin.ofLp ≠ 0 := by
      intro h0
      have hx0 : xMin = 0 := WithLp.ofLp_injective 2 h0
      rw [hx0, norm_zero] at hxMin_norm
      exact zero_ne_one hxMin_norm
    have hc₁ : 0 < q xMin := quadForm_pos_of_posDef hM hxMin_ne
    have hxMax_norm : ‖xMax‖ = 1 := by simpa [S] using hxMax_S
    have hxMax_ne : xMax.ofLp ≠ 0 := by
      intro h0
      have hx0 : xMax = 0 := WithLp.ofLp_injective 2 h0
      rw [hx0, norm_zero] at hxMax_norm
      exact zero_ne_one hxMax_norm
    have hc₂ : 0 < q xMax := quadForm_pos_of_posDef hM hxMax_ne
    refine ⟨q xMin, hc₁, q xMax, hc₂, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [q]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : EuclideanSpace ℝ I := ‖x‖⁻¹ • x
      have hu_S : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hmin_u : q xMin ≤ q u := hxMin hu_S
      have hmax_u : q u ≤ q xMax := hxMax hu_S
      have hqu : q u = ‖x‖⁻¹ ^ 2 * q x := by
        simp [q, u, quadForm_smul]
      rw [hqu] at hmin_u hmax_u
      have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      constructor
      · have hmul := mul_le_mul_of_nonneg_right hmin_u hnx2.le
        have hcancel : ‖x‖⁻¹ ^ 2 * q x * ‖x‖ ^ 2 = q x := by field_simp [hnx.ne']
        rwa [hcancel] at hmul
      · have hmul := mul_le_mul_of_nonneg_right hmax_u hnx2.le
        have hcancel : ‖x‖⁻¹ ^ 2 * q x * ‖x‖ ^ 2 = q x := by field_simp [hnx.ne']
        rwa [hcancel] at hmul

end QuadForm

/-! ### 2. First-Order Variational Optimality and Quadratic-Regularized Subproblems -/

section VariationalOptimality

variable {n : ℕ}

private lemma hasDerivAt_line_of_differentiableAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f xStar) :
    HasDerivAt (fun t : ℝ ↦ f (xStar + t • d)) ⟪d, gradient f xStar⟫_ℝ 0 := by
  have hg : HasFDerivAt (fun t : ℝ ↦ xStar + t • d)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight d) 0 := by
    simpa [zero_add] using ((hasFDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient f xStar)) xStar := by
    rw [← hasGradientAt_iff_hasFDerivAt]
    exact hf.hasGradientAt
  have hf'' : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient f xStar)) (xStar + (0 : ℝ) • d) := by
    simpa using hf'
  have hcomp : HasFDerivAt (fun t : ℝ ↦ f (xStar + t • d))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f xStar)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight d)) 0 :=
    hf''.comp 0 hg
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hcomp.hasDerivAt

private lemma tendsto_slope_line_zero_right {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f xStar) :
    Tendsto (slope (fun t : ℝ ↦ f (xStar + t • d)) 0)
      (𝓝[>] 0) (𝓝 ⟪d, gradient f xStar⟫_ℝ) := by
  have h := (hasDerivAt_line_of_differentiableAt hf (d := d)).tendsto_slope_zero_right
  refine h.congr fun t ↦ ?_
  rw [slope_def_field, zero_add, zero_smul, add_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

private lemma inner_gradient_le_sub_of_convexOn {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (hf_diff : Differentiable ℝ f) {xStar x : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ X) (hx : x ∈ X) :
    ⟪x - xStar, gradient f xStar⟫_ℝ ≤ f x - f xStar := by
  have hslope_lim := tendsto_slope_line_zero_right (hf_diff xStar) (d := x - xStar)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      slope (fun s : ℝ ↦ f (xStar + s • (x - xStar))) 0 t ≤ f x - f xStar := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with t ht
    rcases ht with ⟨ht0, ht1⟩
    have hconv_pt : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hf_le : f (xStar + t • (x - xStar)) ≤ (1 - t) * f xStar + t * f x := by
      rw [← hconv_pt]
      exact hf_conv.2 hxStar hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    rw [div_le_iff₀ ht0]
    linarith
  exact le_of_tendsto hslope_lim hev

/-- First-order variational optimality characterization for minimizing `x ↦ θ x + f x` over a
convex set `X` when `θ` and `f` are convex on `X` and `f` is differentiable:
`xStar ∈ X` minimizes `θ + f` on `X` if and only if
`∀ x ∈ X, 0 ≤ θ x - θ xStar + ⟪x - xStar, gradient f xStar⟫_ℝ`. -/
theorem isMinOn_add_iff_variational {X : Set (EuclideanSpace ℝ (Fin n))}
    {θ f : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ConvexOn ℝ X θ) (hf_conv : ConvexOn ℝ X f)
    (hf_diff : Differentiable ℝ f) {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ X ∧ IsMinOn (fun x ↦ θ x + f x) X xStar) ↔
      (xStar ∈ X ∧ ∀ x ∈ X, 0 ≤ θ x - θ xStar + ⟪x - xStar, gradient f xStar⟫_ℝ) := by
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    have hslope_lim := tendsto_slope_line_zero_right (hf_diff xStar) (d := x - xStar)
    have hlim : Tendsto (fun t : ℝ ↦ θ x - θ xStar +
        slope (fun s : ℝ ↦ f (xStar + s • (x - xStar))) 0 t)
        (𝓝[>] 0) (𝓝 (θ x - θ xStar + ⟪x - xStar, gradient f xStar⟫_ℝ)) :=
      tendsto_const_nhds.add hslope_lim
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ θ x - θ xStar + slope (fun s : ℝ ↦ f (xStar + s • (x - xStar))) 0 t := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with t ht
      rcases ht with ⟨ht0, ht1⟩
      have hpt_eq : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hpt_mem : xStar + t • (x - xStar) ∈ X := by
        rw [← hpt_eq]
        exact hθ.1 hxStar hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hθ_le : θ (xStar + t • (x - xStar)) ≤ (1 - t) * θ xStar + t * θ x := by
        rw [← hpt_eq]
        exact hθ.2 hxStar hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hmin_le : θ xStar + f xStar ≤
          θ (xStar + t • (x - xStar)) + f (xStar + t • (x - xStar)) := hmin hpt_mem
      have hcomb : 0 ≤ t * (θ x - θ xStar) + (f (xStar + t • (x - xStar)) - f xStar) := by
        linarith
      rw [slope_def_field]
      simp only [zero_smul, add_zero, sub_zero]
      have hdiv : 0 ≤ (t * (θ x - θ xStar) + (f (xStar + t • (x - xStar)) - f xStar)) / t :=
        div_nonneg hcomb ht0.le
      rwa [add_div, mul_div_cancel_left₀ _ ht0.ne'] at hdiv
    exact ge_of_tendsto hlim hev
  · rintro ⟨hxStar, hvi⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    have hf_ineq := inner_gradient_le_sub_of_convexOn hf_conv hf_diff hxStar hx
    have hvi_x := hvi x hx
    change θ xStar + f xStar ≤ θ x + f x
    linarith

/-- Quadratic-regularized linear-proximal term
`-⟪g, x⟫_ℝ + c + (1 / 2) * quadForm M (x - x₀).ofLp` appearing in penalty-proximal ALM
primal subproblems. -/
noncomputable def quadRegTerm (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪g, x⟫_ℝ + c + (1 / 2) * quadForm M (x - x₀).ofLp

/-- Definitional unfolding of `quadRegTerm`. -/
theorem quadRegTerm_def (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    quadRegTerm g c M x₀ x = -⟪g, x⟫_ℝ + c + (1 / 2) * quadForm M (x - x₀).ofLp :=
  rfl

private lemma hasGradientAt_quadRegTerm_of_isSymm (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadRegTerm g c M x₀) (-g + Matrix.toEuclideanLin M (x - x₀)) x := by
  let LM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -⟪g, y⟫_ℝ + c)
      (-(innerSL ℝ g)) x := by
    simpa using ((innerSL ℝ g).hasFDerivAt.neg).add_const c
  have hquad_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ quadForm M (y - x₀).ofLp) =
      fun y ↦ ⟪y - x₀, LM (y - x₀)⟫_ℝ := by
    ext y
    exact (inner_toEuclideanLin_right M (y - x₀) (y - x₀)).symm
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hLM_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ LM (y - x₀)) LM x :=
    LM.hasFDerivAt.comp x hsub
  have hquad_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ quadForm M (y - x₀).ofLp)
      ((fderivInnerCLM ℝ (x - x₀, LM (x - x₀))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod LM)) x := by
    rw [hquad_eq]
    exact hsub.inner ℝ hLM_sub
  have htotal := hlin.add (hquad_fd.const_mul (1 / 2 : ℝ))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htotal.congr_fderiv ?_
  ext v
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, smul_eq_mul, LM]
  have hsymm : ⟪x - x₀, LM v⟫_ℝ = ⟪LM (x - x₀), v⟫_ℝ := by
    change ⟪x - x₀, Matrix.toEuclideanLin M v⟫_ℝ = ⟪Matrix.toEuclideanLin M (x - x₀), v⟫_ℝ
    rw [inner_toEuclideanLin_right, real_inner_comm, inner_toEuclideanLin_right,
      dotProduct_mulVec_symm hM]
  change -⟪g, v⟫_ℝ + 1 / 2 * (⟪x - x₀, LM v⟫_ℝ + ⟪v, LM (x - x₀)⟫_ℝ) =
    ⟪-g + LM (x - x₀), v⟫_ℝ
  rw [hsymm, real_inner_comm v (LM (x - x₀)), inner_add_left, inner_neg_left,
    real_inner_comm (LM (x - x₀)) v]
  ring

/-- Differentiability of `quadRegTerm g c M x₀` on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_quadRegTerm (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (quadRegTerm g c M x₀) := by
  let Msym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (M + Mᵀ)
  have hMsym : Msym.IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have heq : quadRegTerm g c M x₀ = quadRegTerm g c Msym x₀ := by
    ext x
    have hq : quadForm Msym (x - x₀).ofLp = quadForm M (x - x₀).ofLp := by
      rw [quadForm_smul_matrix, quadForm_add_matrix, quadForm_def Mᵀ,
        dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm, ← quadForm_def]
      ring
    simp only [quadRegTerm_def]
    rw [hq]
  rw [heq]
  exact fun x ↦ (hasGradientAt_quadRegTerm_of_isSymm g c hMsym x₀ x).differentiableAt

/-- Gradient formula `gradient (quadRegTerm g c M x₀) x = -g + Matrix.toEuclideanLin M (x - x₀)`
for symmetric `M`. -/
theorem gradient_quadRegTerm_of_isSymm (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadRegTerm g c M x₀) x = -g + Matrix.toEuclideanLin M (x - x₀) :=
  (hasGradientAt_quadRegTerm_of_isSymm g c hM x₀ x).gradient

/-- Gradient formula `gradient (quadRegTerm g c M x₀) x = -g + Matrix.toEuclideanLin M (x - x₀)`
when `M.PosSemidef`. -/
@[simp, grind =]
theorem gradient_quadRegTerm (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadRegTerm g c M x₀) x = -g + Matrix.toEuclideanLin M (x - x₀) :=
  gradient_quadRegTerm_of_isSymm g c (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) x₀ x

/-- Convexity of `quadRegTerm g c M x₀` on any convex set `X` when `M.PosSemidef`. -/
theorem convexOn_quadRegTerm {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    (g : EuclideanSpace ℝ (Fin n)) (c : ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ X (quadRegTerm g c M x₀) := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc (a • x + b • y) - x₀
        = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hquad_ineq : quadForm M (a • (x - x₀) + b • (y - x₀)).ofLp ≤
      a * quadForm M (x - x₀).ofLp + b * quadForm M (y - x₀).ofLp := by
    have hdiff_id : a * quadForm M (x - x₀).ofLp + b * quadForm M (y - x₀).ofLp -
        quadForm M (a • (x - x₀) + b • (y - x₀)).ofLp =
        a * b * quadForm M ((x - x₀) - (y - x₀)).ofLp := by
      change a * quadForm M (x - x₀).ofLp + b * quadForm M (y - x₀).ofLp -
        quadForm M (a • (x - x₀).ofLp + b • (y - x₀).ofLp) =
        a * b * quadForm M ((x - x₀).ofLp - (y - x₀).ofLp)
      rw [quadForm_add_of_isSymm hsymm, quadForm_smul, quadForm_smul,
        quadForm_sub_of_isSymm hsymm]
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hnn : 0 ≤ a * b * quadForm M ((x - x₀) - (y - x₀)).ofLp :=
      mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg_of_posSemidef hM _)
    linarith
  simp only [quadRegTerm_def, inner_add_right, real_inner_smul_right, smul_eq_mul]
  rw [hcomb]
  have hc_eq : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- First-order variational optimality characterization for minimizing `θ + quadRegTerm g c M x₀`
over `X` when `θ` is convex on `X` and `M.PosSemidef`. -/
theorem isMinOn_add_quadRegTerm_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ConvexOn ℝ X θ)
    (g : EuclideanSpace ℝ (Fin n)) (c : ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin n)) {xStar : EuclideanSpace ℝ (Fin n)} :
    (xStar ∈ X ∧ IsMinOn (fun x ↦ θ x + quadRegTerm g c M x₀ x) X xStar) ↔
      (xStar ∈ X ∧ ∀ x ∈ X,
        0 ≤ θ x - θ xStar + ⟪x - xStar, -g + Matrix.toEuclideanLin M (xStar - x₀)⟫_ℝ) := by
  rw [isMinOn_add_iff_variational hθ (convexOn_quadRegTerm hθ.1 g c hM x₀)
    (differentiable_quadRegTerm g c M x₀), gradient_quadRegTerm g c hM x₀ xStar]

/-- Existence and uniqueness of the minimizer of `x ↦ θ x + quadRegTerm g c M x₀ x` over a
nonempty closed convex set `X` when `θ` is convex and lower semicontinuous on `X` and `M` is
positive definite. -/
theorem existsUnique_quadRegMinOn {X : Set (EuclideanSpace ℝ (Fin n))} (hXne : X.Nonempty)
    (hXcl : IsClosed X) {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ConvexOn ℝ X θ)
    (hθ_lsc : LowerSemicontinuousOn θ X) (g : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ X ∧ IsMinOn (fun x ↦ θ x + quadRegTerm g c M x₀ x) X xStar := by
  set Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ θ x + quadRegTerm g c M x₀ x
  obtain ⟨xRef, hxRef⟩ := hXne
  obtain ⟨l, c₀, hl_le, -⟩ :=
    hθ.exists_affine_le_of_lt (𝕜 := ℝ) (a := θ xRef - 1) hxRef (by linarith) hXcl hθ_lsc
  rcases exists_pos_norm_sq_bounds_quadForm hM with ⟨c₁, hc₁_pos, _, _, hbounds⟩
  have hlow : ∀ x ∈ X,
      (c₀ + l x₀ - ⟪g, x₀⟫_ℝ + c) - (‖l‖ + ‖g‖) * ‖x - x₀‖ +
        (c₁ / 2) * ‖x - x₀‖ ^ 2 ≤ Φ x := by
    intro x hx
    have hθx : l x + c₀ ≤ θ x := by
      simpa using hl_le ⟨x, hx⟩
    have hl_diff : l x - l x₀ = l (x - x₀) := (map_sub l x x₀).symm
    have hl_norm : -(‖l‖ * ‖x - x₀‖) ≤ l (x - x₀) :=
      neg_le_of_abs_le ((Real.norm_eq_abs _).symm ▸ l.le_opNorm (x - x₀))
    have hg_split : -⟪g, x⟫_ℝ = -⟪g, x₀⟫_ℝ - ⟪g, x - x₀⟫_ℝ := by
      rw [inner_sub_right]
      ring
    have hg_norm : -(‖g‖ * ‖x - x₀‖) ≤ -⟪g, x - x₀⟫_ℝ := by
      have hcs := abs_real_inner_le_norm g (x - x₀)
      linarith [(abs_le.mp hcs).2]
    have hq_lb : c₁ * ‖x - x₀‖ ^ 2 ≤ quadForm M (x - x₀).ofLp := (hbounds (x - x₀)).1
    dsimp only [Φ, quadRegTerm]
    linarith
  set α : ℝ := c₀ + l x₀ - ⟪g, x₀⟫_ℝ + c
  set β : ℝ := ‖l‖ + ‖g‖
  have hβ_nn : 0 ≤ β := by positivity
  set R₁ : ℝ := (2 / c₁) * (β + |Φ xRef - α| + 1) + 1
  set R : ℝ := max ‖xRef - x₀‖ R₁
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hcoercive : ∀ x ∈ X, R < ‖x - x₀‖ → Φ xRef < Φ x := by
    intro x hx hRx
    have hR₁x : R₁ < ‖x - x₀‖ := lt_of_le_of_lt (le_max_right _ _) hRx
    have hR₁_gt_one : 1 < ‖x - x₀‖ := by
      have hpos : 0 ≤ (2 / c₁) * (β + |Φ xRef - α| + 1) := by positivity
      linarith
    have hlin_lt : (2 / c₁) * (β + |Φ xRef - α| + 1) < ‖x - x₀‖ := by linarith
    have hmul1 : β + |Φ xRef - α| + 1 < (c₁ / 2) * ‖x - x₀‖ := by
      have h := mul_lt_mul_of_pos_left hlin_lt (half_pos hc₁_pos)
      have hcancel : (c₁ / 2) * ((2 / c₁) * (β + |Φ xRef - α| + 1)) =
          β + |Φ xRef - α| + 1 := by
        field_simp [hc₁_pos.ne']
      rwa [hcancel] at h
    have hmul2 : (β + |Φ xRef - α| + 1) * ‖x - x₀‖ < (c₁ / 2) * ‖x - x₀‖ ^ 2 := by
      have h := mul_lt_mul_of_pos_right hmul1 (lt_trans zero_lt_one hR₁_gt_one)
      simpa [sq, mul_assoc] using h
    have habs_le : Φ xRef - α ≤ (|Φ xRef - α| + 1) * ‖x - x₀‖ := by
      have h1 : Φ xRef - α ≤ |Φ xRef - α| + 1 := by linarith [le_abs_self (Φ xRef - α)]
      have h2 : |Φ xRef - α| + 1 ≤ (|Φ xRef - α| + 1) * ‖x - x₀‖ := by
        nlinarith [abs_nonneg (Φ xRef - α)]
      exact h1.trans h2
    have hlow_x := hlow x hx
    linarith
  set K : Set (EuclideanSpace ℝ (Fin n)) := X ∩ Metric.closedBall x₀ R
  have hxRef_K : xRef ∈ K := ⟨hxRef, by simp [dist_eq_norm, R]⟩
  have hK_ne : K.Nonempty := ⟨xRef, hxRef_K⟩
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ R).inter_left hXcl
  have hΦ_lsc_X : LowerSemicontinuousOn Φ X :=
    hθ_lsc.add (differentiable_quadRegTerm g c M x₀).continuous.continuousOn.lowerSemicontinuousOn
  have hΦ_lsc_K : LowerSemicontinuousOn Φ K := hΦ_lsc_X.mono inter_subset_left
  obtain ⟨xStar, hxStar_K, hxStar_minK⟩ := hΦ_lsc_K.exists_isMinOn hK_ne hK_comp
  have hxStar_X : xStar ∈ X := hxStar_K.1
  have hxStar_min : IsMinOn Φ X xStar := by
    intro x hx
    by_cases hball : ‖x - x₀‖ ≤ R
    · exact hxStar_minK ⟨hx, by simpa [dist_eq_norm] using hball⟩
    · exact le_trans (hxStar_minK hxRef_K) (hcoercive x hx (lt_of_not_ge hball)).le
  refine ⟨xStar, ⟨hxStar_X, hxStar_min⟩, fun y ⟨hy_X, hy_min⟩ ↦ ?_⟩
  have hvi_x := (isMinOn_add_quadRegTerm_iff hθ g c hM.posSemidef x₀).mp ⟨hxStar_X, hxStar_min⟩
  have hvi_y := (isMinOn_add_quadRegTerm_iff hθ g c hM.posSemidef x₀).mp ⟨hy_X, hy_min⟩
  have h1 := hvi_x.2 y hy_X
  have h2 := hvi_y.2 xStar hxStar_X
  have hsum : 0 ≤ ⟪y - xStar, -g + Matrix.toEuclideanLin M (xStar - x₀)⟫_ℝ +
      ⟪xStar - y, -g + Matrix.toEuclideanLin M (y - x₀)⟫_ℝ := by linarith
  have hcancel : ⟪y - xStar, -g + Matrix.toEuclideanLin M (xStar - x₀)⟫_ℝ +
      ⟪xStar - y, -g + Matrix.toEuclideanLin M (y - x₀)⟫_ℝ =
      -quadForm M (y - xStar).ofLp := by
    have hneg : xStar - y = -(y - xStar) := (neg_sub y xStar).symm
    have hdiff_M : Matrix.toEuclideanLin M (xStar - x₀) - Matrix.toEuclideanLin M (y - x₀) =
        -(Matrix.toEuclideanLin M (y - xStar)) := by
      rw [← map_sub, ← map_neg]
      congr 1
      abel
    rw [hneg, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
    have hsub_g : (-g + Matrix.toEuclideanLin M (xStar - x₀)) -
        (-g + Matrix.toEuclideanLin M (y - x₀)) =
        Matrix.toEuclideanLin M (xStar - x₀) - Matrix.toEuclideanLin M (y - x₀) := by abel
    rw [hsub_g, hdiff_M, inner_neg_right, inner_toEuclideanLin_right, ← quadForm_def]
  rw [hcancel] at hsum
  have hq_le : quadForm M (y - xStar).ofLp ≤ 0 := by linarith
  have hq_nn : 0 ≤ quadForm M (y - xStar).ofLp := quadForm_nonneg_of_posSemidef hM.posSemidef _
  have hq_zero : quadForm M (y - xStar).ofLp = 0 := le_antisymm hq_le hq_nn
  have hsub_zero : (y - xStar).ofLp = 0 := (quadForm_eq_zero_iff_of_posDef hM).mp hq_zero
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hsub_zero)

end VariationalOptimality

/-! ### 3. Quasi-Fejér Convergence and Weighted Matrix Contraction -/

section QuasiFejer

/-- Strong cluster-point convergence for `Optimization.IsQuasiFejerMonotone`: if `u` is
quasi-Fejér monotone with respect to `U` and `uBar ∈ U` is a strong cluster point of `u`, then
`u` converges strongly to `uBar`. -/
theorem quasiFejer_tendsto_of_clusterPt {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {u : ℕ → E} (hu : Optimization.IsQuasiFejerMonotone U u) {uBar : E} (huBar : uBar ∈ U)
    (hcl : ClusterPt uBar (Filter.map u atTop)) :
    Tendsto u atTop (𝓝 uBar) := by
  obtain ⟨l, hl_nn, hl_lim⟩ := hu.exists_tendsto_norm_sub huBar
  have hl_zero : l = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) hl_nn
    rw [zero_add]
    have hfreq := clusterPt_iff_frequently.mp hcl (Metric.ball uBar (δ / 2))
      (Metric.ball_mem_nhds uBar (half_pos hδ))
    rw [Filter.frequently_map] at hfreq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl_lim (δ / 2) (half_pos hδ)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨k, hkN, hk_ball⟩ := hfreq N
    have h1 : |‖u k - uBar‖ - l| < δ / 2 := by simpa [Real.dist_eq] using hN k hkN
    have h2 : ‖u k - uBar‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hk_ball
    linarith [(abs_lt.mp h1).1]
  rw [hl_zero] at hl_lim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hl_lim

/-- Strong subsequential cluster-point convergence for `Optimization.IsQuasiFejerMonotone`. -/
theorem quasiFejer_tendsto_of_subseq {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {u : ℕ → E} (hu : Optimization.IsQuasiFejerMonotone U u) {uBar : E} (huBar : uBar ∈ U)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hsub : Tendsto (u ∘ φ) atTop (𝓝 uBar)) :
    Tendsto u atTop (𝓝 uBar) :=
  quasiFejer_tendsto_of_clusterPt hu huBar
    ((hsub.mapClusterPt.of_comp hφ.tendsto_atTop).clusterPt)

/-- Boundedness and strong cluster-point convergence for `Optimization.IsQuasiFejerMonotone`
with respect to a nonempty set `U`. -/
theorem quasiFejer_isBounded_and_tendsto_of_clusterPt {E : Type*} [NormedAddCommGroup E]
    {U : Set E} (hU : U.Nonempty) {u : ℕ → E} (hu : Optimization.IsQuasiFejerMonotone U u) :
    Bornology.IsBounded (Set.range u) ∧
      ∀ uBar ∈ U, ClusterPt uBar (Filter.map u atTop) → Tendsto u atTop (𝓝 uBar) :=
  ⟨hu.isBounded_range hU, fun _ huBar hcl ↦ quasiFejer_tendsto_of_clusterPt hu huBar hcl⟩

/-- Matrix-weighted quasi-Fejér monotonicity of `u : ℕ → EuclideanSpace ℝ I` with respect to `U`
and matrix `M`: for every `z ∈ U`, there exists a nonnegative summable sequence `ε` such that
`quadForm M (u (k + 1) - z).ofLp ≤ quadForm M (u k - z).ofLp + ε k` for all `k`. -/
def IsMetricQuasiFejer {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (U : Set (EuclideanSpace ℝ I)) (u : ℕ → EuclideanSpace ℝ I) : Prop :=
  ∀ z ∈ U, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤ quadForm M (u k - z).ofLp + ε k

/-- Definitional unfolding of `IsMetricQuasiFejer`. -/
theorem isMetricQuasiFejer_def {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (U : Set (EuclideanSpace ℝ I)) (u : ℕ → EuclideanSpace ℝ I) :
    IsMetricQuasiFejer M U u =
      (∀ z ∈ U, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤ quadForm M (u k - z).ofLp + ε k) :=
  rfl

@[simp, grind =]
theorem isMetricQuasiFejer_iff {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    {U : Set (EuclideanSpace ℝ I)} {u : ℕ → EuclideanSpace ℝ I} :
    IsMetricQuasiFejer M U u ↔
      ∀ z ∈ U, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤ quadForm M (u k - z).ofLp + ε k :=
  Iff.rfl

/-- At `M = 1`, `IsMetricQuasiFejer` coincides with `Optimization.IsQuasiFejerMonotone`. -/
theorem isMetricQuasiFejer_one_iff {I : Type*} [Fintype I] [DecidableEq I]
    {U : Set (EuclideanSpace ℝ I)} {u : ℕ → EuclideanSpace ℝ I} :
    IsMetricQuasiFejer (1 : Matrix I I ℝ) U u ↔ Optimization.IsQuasiFejerMonotone U u := by
  simp only [isMetricQuasiFejer_iff, Optimization.isQuasiFejerMonotone_iff]
  refine forall₂_congr fun z _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have heq : ∀ w : EuclideanSpace ℝ I, quadForm (1 : Matrix I I ℝ) (w - z).ofLp = ‖w - z‖ ^ 2 :=
    fun w ↦ by simpa [WithLp.ofLp_sub] using quadForm_one_ofLp (w - z)
  rw [heq (u (k + 1)), heq (u k)]

/-- Antitonicity of `IsMetricQuasiFejer` in the target set `U`. -/
theorem IsMetricQuasiFejer.mono {I : Type*} [Fintype I] {M : Matrix I I ℝ}
    {U U' : Set (EuclideanSpace ℝ I)} {u : ℕ → EuclideanSpace ℝ I} (hsub : U' ⊆ U)
    (hu : IsMetricQuasiFejer M U u) : IsMetricQuasiFejer M U' u :=
  fun z hz ↦ hu z (hsub hz)

/-- Convergence of the matrix-weighted squared anchor distance `quadForm M (u k - z).ofLp` for
every `z ∈ U` when `M.PosSemidef`. -/
theorem IsMetricQuasiFejer.exists_tendsto_quadForm_sub {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) {U : Set (EuclideanSpace ℝ I)}
    {u : ℕ → EuclideanSpace ℝ I} (hu : IsMetricQuasiFejer M U u) {z : EuclideanSpace ℝ I}
    (hz : z ∈ U) :
    ∃ l ≥ 0, Tendsto (fun k ↦ quadForm M (u k - z).ofLp) atTop (𝓝 l) := by
  obtain ⟨ε, hε0, hε_sum, hrec⟩ := hu z hz
  exact (quasi_fejer_additive (u := fun k ↦ quadForm M (u k - z).ofLp) (b := fun _ ↦ 0)
    (ε := ε) (fun k ↦ quadForm_nonneg_of_posSemidef hM _) (fun _ ↦ le_rfl) hε0
    (fun k ↦ by simpa only [sub_zero] using hrec k) hε_sum).2.2

/-- Boundedness of `Set.range u` for an `M`-quasi-Fejér monotone sequence when `M.PosDef` and
`U.Nonempty`. -/
theorem IsMetricQuasiFejer.isBounded_range {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.PosDef) {U : Set (EuclideanSpace ℝ I)}
    {u : ℕ → EuclideanSpace ℝ I} (hu : IsMetricQuasiFejer M U u) (hU : U.Nonempty) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨z₀, hz₀⟩ := hU
  obtain ⟨l, -, hl⟩ := hu.exists_tendsto_quadForm_sub hM.posSemidef hz₀
  obtain ⟨c₁, hc₁_pos, _, _, hbounds⟩ := exists_pos_norm_sq_bounds_quadForm hM
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ ‖u k - z₀‖)
  let R₁ : ℝ := Real.sqrt ((|l| + 1) / c₁)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M₀ R₁ + ‖z₀‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hkz : ‖u k - z₀‖ ≤ max M₀ R₁ := by
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ ‖u j - z₀‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hkN : N ≤ k := Nat.le_of_not_ge hk
      have hdist : |quadForm M (u k - z₀).ofLp - l| < 1 := by
        simpa [Real.dist_eq] using hN k hkN
      have hq_le : quadForm M (u k - z₀).ofLp ≤ |l| + 1 := by
        linarith [(abs_lt.mp hdist).2, le_abs_self l]
      have hnorm_sq : ‖u k - z₀‖ ^ 2 ≤ (|l| + 1) / c₁ := by
        rw [le_div_iff₀ hc₁_pos, mul_comm]
        exact (hbounds (u k - z₀)).1.trans hq_le
      have hnorm_le : ‖u k - z₀‖ ≤ R₁ := by
        rw [← Real.sqrt_sq (norm_nonneg (u k - z₀))]
        exact Real.sqrt_le_sqrt hnorm_sq
      exact hnorm_le.trans (le_max_right _ _)
  calc ‖u k‖ = ‖(u k - z₀) + z₀‖ := by abel_nf
    _ ≤ ‖u k - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ max M₀ R₁ + ‖z₀‖ := add_le_add_left hkz _

/-- Strong convergence from a cluster point in `U` for an `M`-quasi-Fejér monotone sequence when
`M.PosDef`. -/
theorem IsMetricQuasiFejer.tendsto_of_clusterPt {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.PosDef) {U : Set (EuclideanSpace ℝ I)}
    {u : ℕ → EuclideanSpace ℝ I} (hu : IsMetricQuasiFejer M U u)
    {uBar : EuclideanSpace ℝ I} (huBar : uBar ∈ U)
    (hcl : ClusterPt uBar (Filter.map u atTop)) :
    Tendsto u atTop (𝓝 uBar) := by
  obtain ⟨l, hl_nn, hl_lim⟩ := hu.exists_tendsto_quadForm_sub hM.posSemidef huBar
  have hcont : Continuous (fun x : EuclideanSpace ℝ I ↦ quadForm M (x - uBar).ofLp) :=
    (continuous_quadForm_ofLp M).comp (continuous_id.sub continuous_const)
  have hl_zero : l = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) hl_nn
    rw [zero_add]
    have hnhds : (fun x : EuclideanSpace ℝ I ↦ quadForm M (x - uBar).ofLp) ⁻¹'
        Metric.ball 0 (δ / 2) ∈ 𝓝 uBar := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)
    have hfreq := clusterPt_iff_frequently.mp hcl _ hnhds
    rw [Filter.frequently_map, Filter.frequently_atTop] at hfreq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl_lim (δ / 2) (half_pos hδ)
    obtain ⟨k, hkN, hk_ball⟩ := hfreq N
    have h1 : |quadForm M (u k - uBar).ofLp - l| < δ / 2 := by
      simpa [Real.dist_eq] using hN k hkN
    have h2 : |quadForm M (u k - uBar).ofLp| < δ / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hk_ball
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
  rw [hl_zero] at hl_lim
  obtain ⟨c₁, hc₁_pos, _, _, hbounds⟩ := exists_pos_norm_sq_bounds_quadForm hM
  have hsq_zero : Tendsto (fun k ↦ ‖u k - uBar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ quadForm M (u k - uBar).ofLp / c₁)
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · rw [le_div_iff₀ hc₁_pos, mul_comm]
      exact (hbounds (u k - uBar)).1
    · have hdiv := hl_lim.div_const c₁
      simpa [zero_div] using hdiv
  have hnorm_zero : Tendsto (fun k ↦ ‖u k - uBar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

/-- Strong convergence from a convergent subsequence for an `M`-quasi-Fejér monotone sequence when
`M.PosDef`. -/
theorem IsMetricQuasiFejer.tendsto_of_subseq {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.PosDef) {U : Set (EuclideanSpace ℝ I)}
    {u : ℕ → EuclideanSpace ℝ I} (hu : IsMetricQuasiFejer M U u)
    {uBar : EuclideanSpace ℝ I} (huBar : uBar ∈ U)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hsub : Tendsto (u ∘ φ) atTop (𝓝 uBar)) :
    Tendsto u atTop (𝓝 uBar) :=
  hu.tendsto_of_clusterPt hM huBar
    ((hsub.mapClusterPt.of_comp hφ.tendsto_atTop).clusterPt)

/-- Any sequence satisfying the strict `M`-weighted Fejér contraction inequality
`quadForm M (u (k + 1) - z).ofLp ≤ quadForm M (u k - z).ofLp - quadForm M (u k - u (k + 1)).ofLp`
on `z ∈ U` with `M.PosSemidef` is `M`-quasi-Fejér monotone with respect to `U`. -/
theorem isMetricQuasiFejer_of_contraction {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.PosSemidef) {U : Set (EuclideanSpace ℝ I)}
    {u : ℕ → EuclideanSpace ℝ I}
    (hcontr : ∀ z ∈ U, ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤
      quadForm M (u k - z).ofLp - quadForm M (u k - u (k + 1)).ofLp) :
    IsMetricQuasiFejer M U u := by
  refine fun z hz ↦ ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
  have hstep := hcontr z hz k
  have hnn := quadForm_nonneg_of_posSemidef hM (u k - u (k + 1)).ofLp
  linarith

/-- Reusable `M`-weighted Fejér contraction theorem on `EuclideanSpace ℝ I` for `M.PosDef` and
`U.Nonempty`: establishes `IsMetricQuasiFejer M U u`, boundedness of `Set.range u`, asymptotic
regularity `quadForm M (u k - u (k + 1)).ofLp → 0` and `u k - u (k + 1) → 0`, and global strong
convergence to a point of `U` whenever subsequential limits of `k ↦ u (k + 1)` belong to `U`. -/
theorem tendsto_of_metric_fejer_contraction {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.PosDef) {U : Set (EuclideanSpace ℝ I)} (hU : U.Nonempty)
    {u : ℕ → EuclideanSpace ℝ I}
    (hcontr : ∀ z ∈ U, ∀ k : ℕ, quadForm M (u (k + 1) - z).ofLp ≤
      quadForm M (u k - z).ofLp - quadForm M (u k - u (k + 1)).ofLp) :
    IsMetricQuasiFejer M U u ∧
      Bornology.IsBounded (Set.range u) ∧
      Tendsto (fun k ↦ quadForm M (u k - u (k + 1)).ofLp) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ u k - u (k + 1)) atTop (𝓝 0) ∧
      ((∀ (uBar : EuclideanSpace ℝ I) (φ : ℕ → ℕ), StrictMono φ →
          Tendsto (fun j ↦ u (φ j + 1)) atTop (𝓝 uBar) → uBar ∈ U) →
        ∃ uBar ∈ U, Tendsto u atTop (𝓝 uBar)) := by
  have hqf : IsMetricQuasiFejer M U u := isMetricQuasiFejer_of_contraction hM.posSemidef hcontr
  have hbdd : Bornology.IsBounded (Set.range u) := hqf.isBounded_range hM hU
  obtain ⟨z₀, hz₀⟩ := hU
  have hq_step_zero : Tendsto (fun k ↦ quadForm M (u k - u (k + 1)).ofLp) atTop (𝓝 0) :=
    (quasi_fejer_additive (u := fun k ↦ quadForm M (u k - z₀).ofLp)
      (b := fun k ↦ quadForm M (u k - u (k + 1)).ofLp) (ε := fun _ ↦ 0)
      (fun _ ↦ quadForm_nonneg_of_posSemidef hM.posSemidef _)
      (fun _ ↦ quadForm_nonneg_of_posSemidef hM.posSemidef _)
      (fun _ ↦ le_rfl) (fun k ↦ by simpa only [add_zero] using hcontr z₀ hz₀ k)
      summable_zero).2.1
  obtain ⟨c₁, hc₁_pos, _, _, hbounds⟩ := exists_pos_norm_sq_bounds_quadForm hM
  have hsq_zero : Tendsto (fun k ↦ ‖u k - u (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ quadForm M (u k - u (k + 1)).ofLp / c₁)
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · rw [le_div_iff₀ hc₁_pos, mul_comm]
      exact (hbounds (u k - u (k + 1))).1
    · have hdiv := hq_step_zero.div_const c₁
      simpa [zero_div] using hdiv
  have hnorm_zero : Tendsto (fun k ↦ ‖u k - u (k + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hdiff_zero : Tendsto (fun k ↦ u k - u (k + 1)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hnorm_zero)
  refine ⟨hqf, hbdd, hq_step_zero, hdiff_zero, fun hcl_mem ↦ ?_⟩
  have hbdd_shift : Bornology.IsBounded (Set.range fun k ↦ u (k + 1)) :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self (k + 1))
  have hcomp : IsCompact (closure (Set.range fun k ↦ u (k + 1))) :=
    hbdd_shift.isCompact_closure
  obtain ⟨uBar, -, φ, hφ, hsub⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  have huBar_mem : uBar ∈ U := hcl_mem uBar φ hφ hsub
  have hsub_full : Tendsto (u ∘ (fun j ↦ φ j + 1)) atTop (𝓝 uBar) := hsub
  have hφ_succ : StrictMono (fun j ↦ φ j + 1) :=
    fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
  exact ⟨uBar, huBar_mem, hqf.tendsto_of_subseq hM huBar_mem hφ_succ hsub_full⟩

end QuasiFejer

/-! ### 4. Dual Cones and Nearest-Point Euclidean Projection -/

section DualCone

/-- Dual multiplier space `ℝ^m` (`Set.univ`) corresponding to linear equality constraints
`A x = b`. -/
def eqDualCone (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Set.univ

/-- Nonnegative dual orthant `ℝ_+^m` (`{lam | ∀ j, 0 ≤ lam j}`) corresponding to linear
inequality constraints `A x ≥ b`. -/
def ineqDualCone (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam | ∀ j : Fin m, 0 ≤ lam.ofLp j}

/-- Definitional unfolding of `eqDualCone`. -/
theorem eqDualCone_def (m : ℕ) : eqDualCone m = Set.univ :=
  rfl

/-- Definitional unfolding of `ineqDualCone`. -/
theorem ineqDualCone_def (m : ℕ) :
    ineqDualCone m = {lam | ∀ j : Fin m, 0 ≤ lam.ofLp j} :=
  rfl

@[simp]
theorem mem_eqDualCone {m : ℕ} (lam : EuclideanSpace ℝ (Fin m)) :
    lam ∈ eqDualCone m :=
  trivial

@[simp, grind =]
theorem mem_ineqDualCone_iff {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ ineqDualCone m ↔ ∀ j : Fin m, 0 ≤ lam.ofLp j :=
  Iff.rfl

/-- `eqDualCone m` is nonempty. -/
theorem eqDualCone_nonempty (m : ℕ) : (eqDualCone m).Nonempty :=
  ⟨0, mem_eqDualCone 0⟩

/-- `eqDualCone m` is closed. -/
theorem isClosed_eqDualCone (m : ℕ) : IsClosed (eqDualCone m) :=
  isClosed_univ

/-- `eqDualCone m` is convex. -/
theorem convex_eqDualCone (m : ℕ) : Convex ℝ (eqDualCone m) :=
  convex_univ

/-- `ineqDualCone m` is nonempty (`0 ∈ ineqDualCone m`). -/
theorem ineqDualCone_nonempty (m : ℕ) : (ineqDualCone m).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `ineqDualCone m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_ineqDualCone (m : ℕ) : IsClosed (ineqDualCone m) := by
  have heq : ineqDualCone m = ⋂ j : Fin m, (fun lam : EuclideanSpace ℝ (Fin m) ↦ lam.ofLp j) ⁻¹'
      Set.Ici (0 : ℝ) := by
    ext lam
    simp [ineqDualCone_def]
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_Ici.preimage ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- `ineqDualCone m` is convex over `ℝ`. -/
theorem convex_ineqDualCone (m : ℕ) : Convex ℝ (ineqDualCone m) := by
  intro x hx y hy a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Nearest-point Euclidean projection of `z : EuclideanSpace ℝ (Fin m)` onto a nonempty closed
convex set `Λ`. -/
noncomputable def projDualCone {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hΛne hΛcl.isComplete hΛcv z)

/-- Membership `projDualCone Λ hΛne hΛcl hΛcv z ∈ Λ`. -/
theorem projDualCone_mem {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (z : EuclideanSpace ℝ (Fin m)) :
    projDualCone Λ hΛne hΛcl hΛcv z ∈ Λ :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hΛne hΛcl.isComplete hΛcv z)).1

/-- Minimal-distance property `‖z - projDualCone ... z‖ = ⨅ w : Λ, ‖z - w‖`. -/
theorem norm_sub_projDualCone_eq_iInf {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖z - projDualCone Λ hΛne hΛcl hΛcv z‖ = ⨅ w : Λ, ‖z - w‖ :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hΛne hΛcl.isComplete hΛcv z)).2

/-- Variational inequality `⟪lam - projDualCone z, z - projDualCone z⟫_ℝ ≤ 0` for all `lam ∈ Λ`. -/
theorem inner_sub_projDualCone_le_zero {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (z : EuclideanSpace ℝ (Fin m)) {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ Λ) :
    ⟪lam - projDualCone Λ hΛne hΛcl hΛcv z, z - projDualCone Λ hΛne hΛcl hΛcv z⟫_ℝ ≤ 0 := by
  rw [real_inner_comm]
  exact (norm_eq_iInf_iff_real_inner_le_zero hΛcv
    (projDualCone_mem Λ hΛne hΛcl hΛcv z)).mp
    (norm_sub_projDualCone_eq_iInf Λ hΛne hΛcl hΛcv z) lam hlam

/-- Unique variational characterization of `projDualCone`: `projDualCone ... z = p` if and only if
`p ∈ Λ` and `∀ lam ∈ Λ, ⟪lam - p, z - p⟫_ℝ ≤ 0`. -/
theorem projDualCone_eq_iff {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (z p : EuclideanSpace ℝ (Fin m)) :
    projDualCone Λ hΛne hΛcl hΛcv z = p ↔
      p ∈ Λ ∧ ∀ lam ∈ Λ, ⟪lam - p, z - p⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨projDualCone_mem Λ hΛne hΛcl hΛcv z,
      fun _ hlam ↦ inner_sub_projDualCone_le_zero Λ hΛne hΛcl hΛcv z hlam⟩
  · rintro ⟨hp_mem, hp_vi⟩
    set q := projDualCone Λ hΛne hΛcl hΛcv z
    have h1 : ⟪q - p, z - p⟫_ℝ ≤ 0 := hp_vi q (projDualCone_mem Λ hΛne hΛcl hΛcv z)
    have h2 : ⟪p - q, z - q⟫_ℝ ≤ 0 := inner_sub_projDualCone_le_zero Λ hΛne hΛcl hΛcv z hp_mem
    have hsq : ‖q - p‖ ^ 2 ≤ 0 := by
      have hid : ‖q - p‖ ^ 2 = ⟪q - p, z - p⟫_ℝ + ⟪p - q, z - q⟫_ℝ := by
        have hneg : p - q = -(q - p) := (neg_sub q p).symm
        have hdiff : (z - p) - (z - q) = q - p := by abel
        rw [hneg, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, hdiff,
          real_inner_self_eq_norm_sq]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Fixed-point property `projDualCone Λ hΛne hΛcl hΛcv z = z` whenever `z ∈ Λ`. -/
theorem projDualCone_of_mem {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ Λ) :
    projDualCone Λ hΛne hΛcl hΛcv z = z := by
  rw [projDualCone_eq_iff]
  exact ⟨hz, fun _ _ ↦ by simp⟩

/-- Projection onto `eqDualCone m` is the identity map. -/
@[simp, grind =]
theorem projDualCone_eqDualCone {m : ℕ} (hne : (eqDualCone m).Nonempty)
    (hcl : IsClosed (eqDualCone m)) (hcv : Convex ℝ (eqDualCone m))
    (z : EuclideanSpace ℝ (Fin m)) :
    projDualCone (eqDualCone m) hne hcl hcv z = z :=
  projDualCone_of_mem (eqDualCone m) hne hcl hcv (mem_eqDualCone z)

/-- Coordinatewise formula `(projDualCone (ineqDualCone m) ... z).ofLp j = max (z.ofLp j) 0` for
projection onto the nonnegative orthant `ineqDualCone m`. -/
@[simp, grind =]
theorem projDualCone_ineqDualCone_apply {m : ℕ} (hne : (ineqDualCone m).Nonempty)
    (hcl : IsClosed (ineqDualCone m)) (hcv : Convex ℝ (ineqDualCone m))
    (z : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (projDualCone (ineqDualCone m) hne hcl hcv z).ofLp j = max (z.ofLp j) 0 := by
  let p : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ max (z.ofLp i) 0
  have hp : projDualCone (ineqDualCone m) hne hcl hcv z = p := by
    rw [projDualCone_eq_iff]
    refine ⟨fun i ↦ le_max_right _ _, fun lam hlam ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, p, RCLike.inner_apply, conj_trivial]
    rcases le_total 0 (z.ofLp i) with hzi | hzi
    · rw [max_eq_left hzi, sub_self, zero_mul]
    · rw [max_eq_right hzi, sub_zero]
      have hl : 0 ≤ lam.ofLp i := hlam i
      nlinarith
  simp only [hp, p, WithLp.ofLp_toLp]

/-- Dual-step variational inequality: if `lamNext = projDualCone Λ ... (lam - τ • r)` with
`0 < τ`, then `0 ≤ ⟪lam' - lamNext, r + τ⁻¹ • (lamNext - lam)⟫_ℝ` for all `lam' ∈ Λ`. -/
theorem inner_sub_projDualCone_dual_step_nonneg {m : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (lam r : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ)
    {lam' : EuclideanSpace ℝ (Fin m)} (hlam' : lam' ∈ Λ) :
    let lamNext := projDualCone Λ hΛne hΛcl hΛcv (lam - τ • r)
    0 ≤ ⟪lam' - lamNext, r + τ⁻¹ • (lamNext - lam)⟫_ℝ := by
  intro lamNext
  have hproj := inner_sub_projDualCone_le_zero Λ hΛne hΛcl hΛcv (lam - τ • r) hlam'
  change ⟪lam' - lamNext, (lam - τ • r) - lamNext⟫_ℝ ≤ 0 at hproj
  have hvec : r + τ⁻¹ • (lamNext - lam) = -(τ⁻¹ • ((lam - τ • r) - lamNext)) := by
    rw [← smul_neg]
    have hinner : -((lam - τ • r) - lamNext) = τ • r + (lamNext - lam) := by abel
    rw [hinner, smul_add, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  rw [hvec, inner_neg_right, real_inner_smul_right]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ.le) hproj)

end DualCone


end Papers.arxiv_2305_03922
