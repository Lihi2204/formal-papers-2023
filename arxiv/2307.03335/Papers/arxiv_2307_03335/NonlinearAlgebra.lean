module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03335.Operators

/-!
# Deterministic Algebra for RSG-NC: Lemmas 2–3, Oblique Projections, and Feasibility Helpers

Deterministic convex-analytic and linear-algebraic foundations for Section 4 (RSG-NC) of Nozawa,
Poirion, and Takeda (`arXiv:2307.03335`): Lemma 2, Sherman–Morrison inversion and Lemma 3,
`barDir`/`dirNC2` bounds, and the nonactive quadratic feasibility helper.

## Main declarations

* `lemma_upper_bound_out_boundary`, `exists_boundary_constants_of_convex`.
* `isUnit_det_one_add_vecMulVec`, `inv_one_add_vecMulVec`, `inv_one_add_vecMulVec_mulVec`,
  `obliqueGram_eq_one_add_vecMulVec_mul`, `muParam_pos`,
  `abs_dotProduct_nuVec_lagrangeMultiplier_le_half`, `obliqueGram_isUnit_det`,
  `dirNC1_eq_neg_projR`, `projR_mulVec_grad_eq`, `lemma_relationship_Z_R`,
  `activeGradMatrix_transpose_sketch_projR`, `activeGradMatrix_transpose_sketch_dirNC1`.
* `dotProduct_lam_barDir_le`, `barDir_pos_and_le_one`, `norm_sq_barDir_pos`,
  `norm_sq_barDir_le_card`, `barDir_div_norm_sq_ge`, `sum_abs_le_sqrt_card_mul_norm`,
  `inner_grad_sketch_dirNC2`, `activeGradMatrix_transpose_sketch_dirNC2`, `norm_sq_dirNC2_eq`.
* `nonactive_quadratic_nonpos_of_le`.

## Source correspondence

Read against `main.tex` (`arXiv:2307.03335`):
* Section 4.2, Lemma 2:
  `lemma_upper_bound_out_boundary`, `exists_boundary_constants_of_convex`.
* Section 4.2–4.3, Lemma 3,
  Eqs.,:
  `obliqueGram_eq_one_add_vecMulVec_mul`, `abs_dotProduct_nuVec_lagrangeMultiplier_le_half`,
  `obliqueGram_isUnit_det`, `dirNC1_eq_neg_projR`, `projR_mulVec_grad_eq`,
  `lemma_relationship_Z_R`, `activeGradMatrix_transpose_sketch_projR`.
* Section 4.2–4.3, Eqs.,
  (`\label{eq:lambda eq1}`–`\label{eq:lambda eq3}`),,: `dotProduct_lam_barDir_le`,
  `barDir_pos_and_le_one`,
  `norm_sq_barDir_pos`, `norm_sq_barDir_le_card`, `barDir_div_norm_sq_ge`,
  `sum_abs_le_sqrt_card_mul_norm`, `inner_grad_sketch_dirNC2`,
  `activeGradMatrix_transpose_sketch_dirNC2`, `norm_sq_dirNC2_eq`.
* Section 4.3, Eq.:
  `nonactive_quadratic_nonpos_of_le`.
-/

public section

noncomputable section

open Real
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2307_03335

/-! ### 1. Lemma 2 -/

section LemmaUpperBoundOutBoundary

variable {n m : ℕ}

/-- **Lemma 2**: if every constraint `g_i` is
`L_g`-smooth and convex on `ℝ^n`, a strictly feasible interior point exists (`HasInteriorPoint g`),
and `ε₀ > 0`, then `HasNonzeroBoundaryExtrema f g x₀ ε₀` (Assumption 4) holds. -/
theorem lemma_upper_bound_out_boundary {Lg ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hint : HasInteriorPoint g) (hε₀ : 0 < ε₀) :
    HasNonzeroBoundaryExtrema f g x₀ ε₀ := by
  rw [hasInteriorPoint_def] at hint; obtain ⟨x_int, hx_int⟩ := hint
  have hcontra : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)),
      g i x = 0 → ‖gradient (g i) x‖ = 0 → False := fun i x hg0 hgrad0 ↦ by
    have hle := (hconv i).add_inner_le_of_hasFDerivAt ((hg i).hasFDerivAt x) x_int
    rw [hg0, norm_eq_zero.mp hgrad0, inner_zero_left, add_zero] at hle; linarith [hx_int i]
  rw [hasNonzeroBoundaryExtrema_def]
  refine ⟨fun i x hx hact ↦ ?_, fun i x hx hinact ↦ ?_⟩
  · have hgi : g i x ≤ 0 := ((mem_levelSet_iff f g x₀ x).mp hx).1 i
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    have hmax0 : max 0 (-g i x) ≤ 0 := by simpa [h0.symm] using hact
    exact hcontra i x (le_antisymm hgi (by linarith [le_max_right (0 : ℝ) (-g i x)])) h0.symm
  · have hgi : g i x ≤ 0 := ((mem_levelSet_iff f g x₀ x).mp hx).1 i
    refine lt_of_le_of_ne hgi fun hg0 ↦ ?_
    have hle0 : ε₀ * ‖gradient (g i) x‖ ≤ 0 := by simpa [hg0] using hinact
    exact hcontra i x hg0 (le_antisymm (nonpos_of_mul_nonpos_right hle0 hε₀) (norm_nonneg _))

/-- Corollary of Lemma 2 and `exists_boundary_constants`: under `L_g`-smooth convex constraints,
a strictly feasible interior point, `ε₀ > 0`, and compactness of `levelSet f g x₀`, there exist
uniform boundary constants `lg > 0` and `gStar ≤ ug < 0`. -/
theorem exists_boundary_constants_of_convex {Lg ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hint : HasInteriorPoint g) (hε₀ : 0 < ε₀) (hcomp : IsCompact (levelSet f g x₀)) :
    ∃ lg ug gStar : ℝ, 0 < lg ∧ ug < 0 ∧ gStar ≤ ug ∧
      (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
        max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖ → lg ≤ ‖gradient (g i) x‖) ∧
      (∀ i : Fin m, ∀ x ∈ levelSet f g x₀,
        ε₀ * ‖gradient (g i) x‖ ≤ max 0 (-g i x) → g i x ≤ ug) ∧
      (∀ i : Fin m, ∀ x ∈ levelSet f g x₀, gStar ≤ g i x) :=
  exists_boundary_constants hg hcomp (lemma_upper_bound_out_boundary hg hconv hint hε₀)

end LemmaUpperBoundOutBoundary

/-! ### 2. Private Matrix & Orthogonal-Projection Helpers -/

section PrivateAlgebraHelpers

private lemma norm_sq_toLp {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma inner_toLp_eq_dotProduct {α : Type*} [Fintype α]
    (u : EuclideanSpace ℝ α) (v : α → ℝ) : ⟪u, WithLp.toLp 2 v⟫_ℝ = u.ofLp ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_mulVec_left {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (v : β → ℝ) (w : α → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_mulVec_right {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (w : α → ℝ) (v : β → ℝ) : w ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ w) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma vecMulVec_mulVec {α β : Type*} [Fintype β] (u : α → ℝ) (v w : β → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_transpose {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_mul {α β γ : Type*} [Fintype β]
    (u : α → ℝ) (v : β → ℝ) (M : Matrix β γ ℝ) :
    Matrix.vecMulVec u v * M = Matrix.vecMulVec u (Mᵀ *ᵥ v) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mul_vecMulVec {α β γ : Type*} [Fintype β]
    (u : α → ℝ) (v w : β → ℝ) (z : γ → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {d n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
variable {ε₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}

private lemma perturbedGradMatrix_eq_sub :
    perturbedGradMatrix f g ε₀ x P =
      activeGradMatrix g ε₀ x - Matrix.vecMulVec (gradient f x).ofLp (nuVec f g ε₀ x P) := by
  rw [perturbedGradMatrix_def]; ext r c; rfl

private lemma projectedGram_symm : (projectedGram g ε₀ x P)ᵀ = projectedGram g ε₀ x P :=
  Matrix.isHermitian_iff_isSymm.mp (projectedGram_isHermitian g ε₀ x P)

private lemma projectedGram_inv_symm :
    ((projectedGram g ε₀ x P)⁻¹)ᵀ = (projectedGram g ε₀ x P)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, projectedGram_symm]

private lemma lagrangeMultiplier_eq_neg_inv :
    lagrangeMultiplier f g ε₀ x P =
      -((projectedGram g ε₀ x P)⁻¹ *ᵥ
        (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x)ᵀ *ᵥ
          ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))) := by
  rw [lagrangeMultiplier_def]; congr 2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]

private lemma projectedGram_mulVec_lagrangeMultiplier (hG : (projectedGram g ε₀ x P).PosDef) :
    projectedGram g ε₀ x P *ᵥ lagrangeMultiplier f g ε₀ x P =
      -(((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x)ᵀ *ᵥ
        ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) := by
  rw [lagrangeMultiplier_eq_neg_inv, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.one_mulVec]

private lemma projZ_mulVec_eq_add :
    projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) =
      (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp +
        ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ lagrangeMultiplier f g ε₀ x P := by
  rw [projZ_def, Matrix.sub_mulVec, Matrix.one_mulVec, lagrangeMultiplier_eq_neg_inv,
    Matrix.mulVec_neg, sub_eq_add_neg]; congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private lemma dotProduct_active_projZ (hG : (projectedGram g ε₀ x P).PosDef)
    (v : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) :
    (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ v) ⬝ᵥ
      (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) = 0 := by
  set A := (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x
  have hzero : Aᵀ *ᵥ (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) = 0 := by
    rw [projZ_mulVec_eq_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec (lagrangeMultiplier f g ε₀ x P) Aᵀ A,
      ← projectedGram_eq_transpose_mul, projectedGram_mulVec_lagrangeMultiplier hG, add_neg_cancel]
  rw [dotProduct_mulVec_left, hzero, dotProduct_zero]

private lemma dotProduct_grad_active_inv (v : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) :
    ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
      (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ v)) =
      -(v ⬝ᵥ lagrangeMultiplier f g ε₀ x P) := by
  rw [dotProduct_mulVec_right, dotProduct_mulVec_right, projectedGram_inv_symm,
    lagrangeMultiplier_eq_neg_inv, dotProduct_neg, dotProduct_comm, neg_neg]

private lemma norm_sq_active_inv (hG : (projectedGram g ε₀ x P).PosDef)
    (v : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) :
    ‖WithLp.toLp 2
      (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ v))‖ ^ 2 =
      v ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ v) := by
  rw [norm_sq_toLp, dotProduct_mulVec_left, Matrix.mulVec_mulVec,
    ← projectedGram_eq_transpose_mul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
    Matrix.one_mulVec, dotProduct_comm]

private lemma norm_sq_grad_eq_add_projZ (hG : (projectedGram g ε₀ x P).PosDef) :
    ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2
          (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ lagrangeMultiplier f g ε₀ x P)‖ ^ 2 +
        ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
  set b := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  set a := ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ lagrangeMultiplier f g ε₀ x P
  set z := projZ g ε₀ x P *ᵥ b
  have horth : a ⬝ᵥ z = 0 := dotProduct_active_projZ hG (lagrangeMultiplier f g ε₀ x P)
  rw [norm_sq_toLp, norm_sq_toLp, norm_sq_toLp,
    show b = z - a from eq_sub_of_add_eq projZ_mulVec_eq_add.symm, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, horth, dotProduct_comm z a, horth]; ring

private lemma quad_projGradNormVec_pos (hG : (projectedGram g ε₀ x P).PosDef)
    (hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}) :
    0 < projGradNormVec g ε₀ x P ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P) := by
  obtain ⟨c⟩ := hne
  let e : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ := Pi.single c (1 : ℝ)
  have hcol : ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ e =
      (sketchMatrix P)ᵀ *ᵥ (gradient (g c.1) x).ofLp := by
    ext r; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, activeGradMatrix_apply, e,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hqpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2
    (show e ≠ 0 from fun h0 ↦ by simpa [e] using congrFun h0 c)
  rw [star_trivial, projectedGram_eq_transpose_mul, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_right, Matrix.transpose_transpose, hcol, ← norm_sq_toLp,
    ← projGradNormVec_apply] at hqpos
  have hs_ne : projGradNormVec g ε₀ x P ≠ 0 := fun h0 ↦ by
    rw [congrFun h0 c, Pi.zero_apply, zero_pow two_ne_zero] at hqpos; exact lt_irrefl 0 hqpos
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hG.inv).2 hs_ne

private lemma quad_nuVec_mul_norm_sq_grad_le (hG : (projectedGram g ε₀ x P).PosDef) :
    (nuVec f g ε₀ x P ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ nuVec f g ε₀ x P)) *
        ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤ 1 / 4 := by
  set b := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  by_cases hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}
  · by_cases hb : ‖WithLp.toLp 2 b‖ = 0
    · rw [hb, zero_pow two_ne_zero, mul_zero]; norm_num
    · set q := projGradNormVec g ε₀ x P ⬝ᵥ
        ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P)
      have hq_pos : 0 < q := quad_projGradNormVec_pos hG hne
      have hnu_quad : nuVec f g ε₀ x P ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ nuVec f g ε₀ x P) =
          (muParam g ε₀ x P / ‖WithLp.toLp 2 b‖) ^ 2 * q := by
        rw [nuVec_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; ring
      rw [hnu_quad, muParam_def]
      change (1 / (2 * Real.sqrt q) / ‖WithLp.toLp 2 b‖) ^ 2 * q * ‖WithLp.toLp 2 b‖ ^ 2 ≤ 1 / 4
      have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      exact le_of_eq (by field_simp [hb, hsqrt_ne]; linarith [Real.sq_sqrt hq_pos.le])
  · have : IsEmpty {i : Fin m // i ∈ activeSet g ε₀ x} := not_nonempty_iff.mp hne
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]; norm_num

end PrivateAlgebraHelpers

/-! ### 3. Sherman–Morrison Inverse and Lemma 3 -/

section LemmaRelationshipZR

private lemma one_add_vecMulVec_mul_inv_candidate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : κ → ℝ} (h : 1 + u ⬝ᵥ v ≠ 0) :
    (1 + Matrix.vecMulVec u v) * (1 - (1 + u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec u v) = 1 := by
  have h1 : (1 : ℝ) - (1 + u ⬝ᵥ v)⁻¹ - (1 + u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ v) = 0 := by field_simp [h]; ring
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, dotProduct_comm v u, smul_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination Matrix.vecMulVec u v i j * h1

/-- **Sherman–Morrison invertibility**: for `u, v : κ → ℝ` with `1 + u ⬝ᵥ v ≠ 0`, the rank-one
perturbation `1 + Matrix.vecMulVec u v` has unit determinant. -/
theorem isUnit_det_one_add_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : κ → ℝ} (h : 1 + u ⬝ᵥ v ≠ 0) : IsUnit (1 + Matrix.vecMulVec u v).det := by
  have hmul := congrArg Matrix.det (one_add_vecMulVec_mul_inv_candidate h)
  rw [Matrix.det_mul, Matrix.det_one] at hmul; exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- **Sherman–Morrison formula**: for `u, v : κ → ℝ` with `1 + u ⬝ᵥ v ≠ 0`,
`(1 + Matrix.vecMulVec u v)⁻¹ = 1 - (1 + u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec u v`. -/
theorem inv_one_add_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : κ → ℝ} (h : 1 + u ⬝ᵥ v ≠ 0) :
    (1 + Matrix.vecMulVec u v)⁻¹ = 1 - (1 + u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec u v := by
  calc (1 + Matrix.vecMulVec u v)⁻¹
      = (1 + Matrix.vecMulVec u v)⁻¹ *
          ((1 + Matrix.vecMulVec u v) * (1 - (1 + u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec u v)) := by
        rw [one_add_vecMulVec_mul_inv_candidate h, Matrix.mul_one]
    _ = 1 - (1 + u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec u v := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_one_add_vecMulVec h),
          Matrix.one_mul]

/-- Eigenvector action of the Sherman–Morrison inverse:
`(1 + Matrix.vecMulVec u v)⁻¹ *ᵥ u = (1 + u ⬝ᵥ v)⁻¹ • u`. -/
theorem inv_one_add_vecMulVec_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : κ → ℝ} (h : 1 + u ⬝ᵥ v ≠ 0) :
    (1 + Matrix.vecMulVec u v)⁻¹ *ᵥ u = (1 + u ⬝ᵥ v)⁻¹ • u := by
  rw [inv_one_add_vecMulVec h, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, dotProduct_comm v u, smul_smul]
  have h1 : (1 : ℝ) - (1 + u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ v) = (1 + u ⬝ᵥ v)⁻¹ := by field_simp [h]; ring
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination u i * h1

variable {d n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
variable {ε₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}

/-- Matrix factorization of the oblique Gram matrix (Eq. `\label{matdecomp}`):
`obliqueGram f g ε₀ x P = (1 + Matrix.vecMulVec ν λ^(k)) * projectedGram g ε₀ x P`. -/
theorem obliqueGram_eq_one_add_vecMulVec_mul (hG : (projectedGram g ε₀ x P).PosDef) :
    obliqueGram f g ε₀ x P =
      (1 + Matrix.vecMulVec (nuVec f g ε₀ x P) (lagrangeMultiplier f g ε₀ x P)) *
        projectedGram g ε₀ x P := by
  rw [obliqueGram_def, perturbedGradMatrix_eq_sub, Matrix.transpose_sub, vecMulVec_transpose,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, ← projectedGram_def, Matrix.add_mul,
    Matrix.one_mul, sub_eq_add_neg, Matrix.mul_assoc (Matrix.vecMulVec _ _),
    Matrix.mul_assoc (Matrix.vecMulVec _ _), vecMulVec_mul, vecMulVec_mul]
  congr 1; rw [projectedGram_symm, projectedGram_mulVec_lagrangeMultiplier hG]
  ext i j; simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.neg_apply, mul_neg,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Positivity of `muParam g ε₀ x P` when the active set is nonempty and `projectedGram` is
positive definite. -/
theorem muParam_pos (hG : (projectedGram g ε₀ x P).PosDef)
    (hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}) : 0 < muParam g ε₀ x P := by
  rw [muParam_def]
  exact one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (quad_projGradNormVec_pos hG hne)))

/-- Cauchy–Schwarz bound `|ν_k ⬝ᵥ λ^(k)| ≤ 1 / 2` from Lemma 3, holding uniformly even when
`activeSet g ε₀ x = ∅` or `(sketchMatrix P)ᵀ *ᵥ ∇f(x) = 0`. -/
theorem abs_dotProduct_nuVec_lagrangeMultiplier_le_half (hG : (projectedGram g ε₀ x P).PosDef) :
    |nuVec f g ε₀ x P ⬝ᵥ lagrangeMultiplier f g ε₀ x P| ≤ 1 / 2 := by
  set b := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  set w := ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ
    ((projectedGram g ε₀ x P)⁻¹ *ᵥ nuVec f g ε₀ x P)
  have hcs : |nuVec f g ε₀ x P ⬝ᵥ lagrangeMultiplier f g ε₀ x P| ≤
      ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2 w‖ := by
    rw [show nuVec f g ε₀ x P ⬝ᵥ lagrangeMultiplier f g ε₀ x P =
      -⟪WithLp.toLp 2 b, WithLp.toLp 2 w⟫_ℝ by
        rw [inner_toLp_eq_dotProduct, dotProduct_grad_active_inv, neg_neg], abs_neg]
    exact abs_real_inner_le_norm (WithLp.toLp 2 b) (WithLp.toLp 2 w)
  have hsq : (‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2 w‖) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, norm_sq_active_inv hG, mul_comm]
    linarith [quad_nuVec_mul_norm_sq_grad_le (f := f) hG]
  exact hcs.trans ((sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).mp hsq)

/-- Nonsingularity of `obliqueGram f g ε₀ x P` whenever `projectedGram` is positive definite. -/
theorem obliqueGram_isUnit_det (hG : (projectedGram g ε₀ x P).PosDef) :
    IsUnit (obliqueGram f g ε₀ x P).det := by
  have hhalf := (abs_le.mp (abs_dotProduct_nuVec_lagrangeMultiplier_le_half (f := f) hG)).1
  rw [obliqueGram_eq_one_add_vecMulVec_mul hG, Matrix.det_mul]
  exact (isUnit_det_one_add_vecMulVec (by linarith)).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)

/-- Exact identity `dirNC1 f g ε₀ x P = -(projR f g ε₀ x P *ᵥ (M_kᵀ *ᵥ ∇f(x)))`. -/
theorem dirNC1_eq_neg_projR
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    dirNC1 f g ε₀ x P = -(projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) := by
  rw [dirNC1_def, projR_def, projR'_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    barLambda_def, Matrix.mulVec_neg, Matrix.mulVec_neg, sub_eq_add_neg]; congr 1
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Exact oblique-projection expansion (from the proof of Lemma 3):
`R_k (M_kᵀ ∇f) = Z_k (M_kᵀ ∇f) + (‖Z_k M_kᵀ ∇f‖² / (1 + ν_k ⬝ᵥ λ^(k))) • M_kᵀ G_k G_M⁻¹ ν_k`. -/
theorem projR_mulVec_grad_eq (hG : (projectedGram g ε₀ x P).PosDef) :
    projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) =
      projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) +
        (‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 /
          (1 + nuVec f g ε₀ x P ⬝ᵥ lagrangeMultiplier f g ε₀ x P)) •
          (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ
            ((projectedGram g ε₀ x P)⁻¹ *ᵥ nuVec f g ε₀ x P)) := by
  set A := (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x
  set G_M := projectedGram g ε₀ x P
  set b := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  set lam := lagrangeMultiplier f g ε₀ x P
  set z := projZ g ε₀ x P *ᵥ b
  set ν := nuVec f g ε₀ x P
  set U := (1 : Matrix _ _ ℝ) + Matrix.vecMulVec ν lam
  have hhalf := (abs_le.mp (abs_dotProduct_nuVec_lagrangeMultiplier_le_half (f := f) hG)).1
  have h1ne : 1 + ν ⬝ᵥ lam ≠ 0 := by linarith
  have hdetU : IsUnit U.det := isUnit_det_one_add_vecMulVec h1ne
  have hdetG : IsUnit G_M.det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hdetUG : IsUnit (U * G_M).det := by rw [Matrix.det_mul]; exact hdetU.mul hdetG
  have hinv_eq : (obliqueGram f g ε₀ x P)⁻¹ = G_M⁻¹ * U⁻¹ := by
    rw [obliqueGram_eq_one_add_vecMulVec_mul hG]
    have hmul : (U * G_M) * (G_M⁻¹ * U⁻¹) = 1 := by
      calc (U * G_M) * (G_M⁻¹ * U⁻¹) = U * (G_M * G_M⁻¹) * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hdetG, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetU]
    calc (U * G_M)⁻¹ = (U * G_M)⁻¹ * ((U * G_M) * (G_M⁻¹ * U⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = G_M⁻¹ * U⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetUG, Matrix.one_mul]
  have hpert_b : ((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ b =
      -(U *ᵥ (G_M *ᵥ lam)) - ‖WithLp.toLp 2 z‖ ^ 2 • ν := by
    have h1 : ((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ b =
        Aᵀ *ᵥ b - ‖WithLp.toLp 2 b‖ ^ 2 • ν := by
      rw [perturbedGradMatrix_eq_sub, Matrix.transpose_sub, vecMulVec_transpose, Matrix.sub_mul,
        Matrix.sub_mulVec, vecMulVec_mul, vecMulVec_mulVec, ← norm_sq_toLp]
      congr 1; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hUlam : U *ᵥ (G_M *ᵥ lam) = G_M *ᵥ lam + ‖WithLp.toLp 2 (A *ᵥ lam)‖ ^ 2 • ν := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, norm_sq_toLp,
        dotProduct_mulVec_left, Matrix.mulVec_mulVec, ← projectedGram_eq_transpose_mul]
    rw [h1, norm_sq_grad_eq_add_projZ hG, ← neg_neg (Aᵀ *ᵥ b),
      ← projectedGram_mulVec_lagrangeMultiplier hG, hUlam, add_smul]
    ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hUinv : U⁻¹ *ᵥ (((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ b) =
      -(G_M *ᵥ lam) - (‖WithLp.toLp 2 z‖ ^ 2 / (1 + ν ⬝ᵥ lam)) • ν := by
    rw [hpert_b, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mulVec, Matrix.mulVec_smul,
      inv_one_add_vecMulVec_mulVec h1ne, smul_smul, div_eq_mul_inv]
  have hR'_b : projR' f g ε₀ x P *ᵥ b =
      -(A *ᵥ lam) - (‖WithLp.toLp 2 z‖ ^ 2 / (1 + ν ⬝ᵥ lam)) • (A *ᵥ (G_M⁻¹ *ᵥ ν)) := by
    rw [projR'_def, hinv_eq]
    have hassoc : (A * (G_M⁻¹ * U⁻¹) * (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ b =
        A *ᵥ (G_M⁻¹ *ᵥ (U⁻¹ *ᵥ (((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ b))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hGinv : G_M⁻¹ *ᵥ (U⁻¹ *ᵥ (((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ b)) =
        -lam - (‖WithLp.toLp 2 z‖ ^ 2 / (1 + ν ⬝ᵥ lam)) • (G_M⁻¹ *ᵥ ν) := by
      rw [hUinv, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdetG, Matrix.one_mulVec, Matrix.mulVec_smul]
    rw [hassoc, hGinv, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul]
  rw [projR_def, Matrix.sub_mulVec, Matrix.one_mulVec, hR'_b, show z = b + A *ᵥ lam from
    projZ_mulVec_eq_add]
  ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Lemma 3**: assuming the projected active
Gram matrix `projectedGram g ε₀ x P` is positive definite, `obliqueGram f g ε₀ x P` is nonsingular,
the oblique projection `projR` satisfies the two-sided quadratic and norm comparisons with `projZ`,
and `M_k d_k` is a descent direction with `⟪∇f(x), M_k d_k⟫ = -(M_kᵀ ∇f(x))ᵀ R_k M_kᵀ ∇f(x)`. -/
theorem lemma_relationship_Z_R (hG : (projectedGram g ε₀ x P).PosDef) :
    IsUnit (obliqueGram f g ε₀ x P).det ∧
      (2 / 3 : ℝ) *
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ≤
        ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) ∧
      ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) ≤
        2 *
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ∧
      ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ≤
        ‖WithLp.toLp 2
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ∧
      ‖WithLp.toLp 2
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ≤
        2 *
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ∧
      ⟪gradient f x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)⟫_ℝ =
        -(((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))) := by
  set A := (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x
  set G_M := projectedGram g ε₀ x P
  set b := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  set lam := lagrangeMultiplier f g ε₀ x P
  set z := projZ g ε₀ x P *ᵥ b
  set r := projR f g ε₀ x P *ᵥ b
  set ν := nuVec f g ε₀ x P
  set w := A *ᵥ (G_M⁻¹ *ᵥ ν)
  set s := 1 + ν ⬝ᵥ lam
  have habs := abs_le.mp (abs_dotProduct_nuVec_lagrangeMultiplier_le_half (f := f) hG)
  have hs_pos : 0 < s := by linarith
  have hr_eq : r = z + (‖WithLp.toLp 2 z‖ ^ 2 / s) • w := projR_mulVec_grad_eq hG
  have hbz : b ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [show b = z - A *ᵥ lam from eq_sub_of_add_eq projZ_mulVec_eq_add.symm, sub_dotProduct,
      dotProduct_active_projZ hG lam, sub_zero, norm_sq_toLp]
  have hbr : b ⬝ᵥ r = ‖WithLp.toLp 2 z‖ ^ 2 / s := by
    rw [hr_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hbz, dotProduct_grad_active_inv,
      show ν ⬝ᵥ lam = s - 1 by ring]
    field_simp [hs_pos.ne']; ring
  have hwz : w ⬝ᵥ z = 0 := dotProduct_active_projZ hG (G_M⁻¹ *ᵥ ν)
  have hnorm_r : ‖WithLp.toLp 2 r‖ ^ 2 =
      ‖WithLp.toLp 2 z‖ ^ 2 + (‖WithLp.toLp 2 z‖ ^ 2 / s) ^ 2 * (ν ⬝ᵥ (G_M⁻¹ *ᵥ ν)) := by
    rw [norm_sq_toLp, hr_eq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm z w, hwz, ← norm_sq_toLp z, ← norm_sq_toLp w,
      norm_sq_active_inv hG]
    ring
  have hq_nonneg : 0 ≤ ν ⬝ᵥ (G_M⁻¹ *ᵥ ν) := by rw [← norm_sq_active_inv hG]; exact sq_nonneg _
  have hprod_le : ‖WithLp.toLp 2 z‖ ^ 2 * (ν ⬝ᵥ (G_M⁻¹ *ᵥ ν)) ≤ 1 / 4 := by
    have hz_le_b : ‖WithLp.toLp 2 z‖ ^ 2 ≤ ‖WithLp.toLp 2 b‖ ^ 2 := by
      linarith [norm_sq_grad_eq_add_projZ (f := f) hG, sq_nonneg ‖WithLp.toLp 2 (A *ᵥ lam)‖]
    exact (mul_le_mul_of_nonneg_right hz_le_b hq_nonneg).trans
      (by rw [mul_comm]; exact quad_nuVec_mul_norm_sq_grad_le (f := f) hG)
  refine ⟨obliqueGram_isUnit_det hG, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbr, le_div_iff₀ hs_pos]; nlinarith [sq_nonneg ‖WithLp.toLp 2 z‖]
  · rw [hbr, div_le_iff₀ hs_pos]; nlinarith [sq_nonneg ‖WithLp.toLp 2 z‖]
  · rw [hnorm_r]; linarith [mul_nonneg (sq_nonneg (‖WithLp.toLp 2 z‖ ^ 2 / s)) hq_nonneg]
  · rw [hnorm_r]
    have hs2 : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith
    have hterm : (‖WithLp.toLp 2 z‖ ^ 2 / s) ^ 2 * (ν ⬝ᵥ (G_M⁻¹ *ᵥ ν)) ≤
        ‖WithLp.toLp 2 z‖ ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hs_pos),
        show (‖WithLp.toLp 2 z‖ ^ 2) ^ 2 * (ν ⬝ᵥ (G_M⁻¹ *ᵥ ν)) =
          ‖WithLp.toLp 2 z‖ ^ 2 * (‖WithLp.toLp 2 z‖ ^ 2 * (ν ⬝ᵥ (G_M⁻¹ *ᵥ ν))) by ring]
      nlinarith [sq_nonneg ‖WithLp.toLp 2 z‖, hs2]
    linarith
  · rw [dirNC1_eq_neg_projR, Matrix.mulVec_neg, WithLp.toLp_neg, inner_neg_right,
      inner_toLp_eq_dotProduct, dotProduct_mulVec_right]

/-- Active-constraint inner-product identity (Eq. `\label{eq:cond_updaterule}`): for every active
`c`, `⟪∇g_c(x), M_k R_k M_kᵀ ∇f(x)⟫ = μ_k (‖M_kᵀ ∇g_c(x)‖ / ‖M_kᵀ ∇f(x)‖) ((M_kᵀ ∇f)ᵀ R_k M_kᵀ ∇f)`.
-/
theorem activeGradMatrix_transpose_sketch_projR (hG : (projectedGram g ε₀ x P).PosDef)
    (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    ⟪gradient (g c.1) x,
        WithLp.toLp 2 (sketchMatrix P *ᵥ
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))⟫_ℝ =
      muParam g ε₀ x P *
        (projGradNormVec g ε₀ x P c /
          ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖) *
        (((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))) := by
  set r := projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)
  have hdet := obliqueGram_isUnit_det (f := f) hG
  have hzero : ((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) *ᵥ r = 0 := by
    dsimp only [r]
    rw [projR_def, projR'_def, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one]
    have hassoc : (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P *
        ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (obliqueGram f g ε₀ x P)⁻¹ *
          (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) =
        (obliqueGram f g ε₀ x P * (obliqueGram f g ε₀ x P)⁻¹) *
          ((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P) := by
      rw [obliqueGram_def]; simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  rw [perturbedGradMatrix_eq_sub, Matrix.transpose_sub, vecMulVec_transpose, Matrix.sub_mul,
    Matrix.sub_mulVec, sub_eq_zero, vecMulVec_mul, vecMulVec_mulVec] at hzero
  have hc := congrFun hzero c
  rw [← Matrix.mulVec_mulVec,
    activeGradMatrix_transpose_mulVec_apply g ε₀ x (WithLp.toLp 2 (sketchMatrix P *ᵥ r)) c] at hc
  rw [hc]; simp only [Pi.smul_apply, nuVec_def, smul_eq_mul]; ring

/-- Active-constraint inner-product identity for `dirNC1`: negation of
`activeGradMatrix_transpose_sketch_projR`. -/
theorem activeGradMatrix_transpose_sketch_dirNC1 (hG : (projectedGram g ε₀ x P).PosDef)
    (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    ⟪gradient (g c.1) x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)⟫_ℝ =
      -(muParam g ε₀ x P *
        (projGradNormVec g ε₀ x P c /
          ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖) *
        (((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
          (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))) := by
  rw [dirNC1_eq_neg_projR, Matrix.mulVec_neg, WithLp.toLp_neg, inner_neg_right,
    activeGradMatrix_transpose_sketch_projR hG c]

end LemmaRelationshipZR

/-! ### 4. Auxiliary Direction `barDir` and `dirNC2` Identities -/

section BarDirAndDirNC2

private lemma sum_eq_pos_sub_neg {κ : Type*} [Fintype κ] (lam : κ → ℝ) :
    ∑ j : κ, lam j =
      (∑ j : κ, if 0 < lam j then lam j else 0) -
        (∑ j : κ, if lam j ≤ 0 then -lam j else 0) := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> linarith

private lemma sum_abs_eq_pos_add_neg {κ : Type*} [Fintype κ] (lam : κ → ℝ) :
    ∑ j : κ, |lam j| =
      (∑ j : κ, if 0 < lam j then lam j else 0) +
        (∑ j : κ, if lam j ≤ 0 then -lam j else 0) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : lam j ≤ 0
    · simp [abs_of_nonpos h, h, not_lt.mpr h]
    · simp [abs_of_pos (not_le.mp h), h, not_le.mp h]

private lemma barDir_ratio_bounds {κ : Type*} [Fintype κ] {ε₂ : ℝ} {lam : κ → ℝ}
    (hε₂ : 0 < ε₂) (hneg : ∃ i₀ : κ, lam i₀ < -ε₂) (hbr : ¬(ε₂ / 2 ≤ -(∑ j : κ, lam j))) :
    let Sneg := ∑ j : κ, if lam j ≤ 0 then -lam j else 0
    let Spos := ∑ j : κ, if 0 < lam j then lam j else 0
    ε₂ < Sneg ∧ ε₂ / 2 < Spos ∧ 0 < Sneg / (2 * Spos) ∧ Sneg / (2 * Spos) < 1 := by
  intro Sneg Spos
  obtain ⟨i₀, hi₀⟩ := hneg
  have hsingle := Finset.single_le_sum (f := fun j : κ ↦ if lam j ≤ 0 then -lam j else 0)
    (fun _ _ ↦ by split_ifs <;> linarith) (Finset.mem_univ i₀)
  simp only [show lam i₀ ≤ 0 by linarith, ↓reduceIte] at hsingle
  have hSneg : ε₂ < Sneg := by linarith
  have hsum : -(∑ j : κ, lam j) = Sneg - Spos := by rw [sum_eq_pos_sub_neg]; ring
  have hlt : Sneg - Spos < ε₂ / 2 := by linarith [lt_of_not_ge hbr]
  have hden_pos : 0 < 2 * Spos := by linarith
  exact ⟨hSneg, by linarith, div_pos (by linarith) hden_pos,
    (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Descent inner-product bound `lam ⬝ᵥ barDir ε₂ lam ≤ -(ε₂ / 2)` for both branches of `barDir`
(Eqs. `\label{eq:Algorithm3 descent direction1}`–`\label{eq:Algorithm3 descent direction2}`). -/
theorem dotProduct_lam_barDir_le {κ : Type*} [Fintype κ] {ε₂ : ℝ} {lam : κ → ℝ}
    (hε₂ : 0 < ε₂) (hneg : ∃ i₀ : κ, lam i₀ < -ε₂) :
    lam ⬝ᵥ barDir ε₂ lam ≤ -(ε₂ / 2) := by
  rw [barDir_def]
  split_ifs with hbr
  · simp only [dotProduct, mul_one]; linarith
  · set Sneg := ∑ j : κ, if lam j ≤ 0 then -lam j else 0
    set Spos := ∑ j : κ, if 0 < lam j then lam j else 0
    obtain ⟨hSneg, hSpos, _, _⟩ := barDir_ratio_bounds hε₂ hneg hbr
    have h1 : ∑ i : κ, lam i * stepNonpos (lam i) = -Sneg := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : lam i ≤ 0
        · simp [stepNonpos_of_nonpos h, h]
        · simp [stepNonpos_of_pos (not_le.mp h), h]
    have h2 : ∑ i : κ, lam i * stepPos (lam i) = Spos :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : 0 < lam i
        · simp [stepPos_of_pos h, h]
        · simp [stepPos_of_nonpos (not_lt.mp h), h]
    have hdot : lam ⬝ᵥ (fun i ↦ stepNonpos (lam i) + (Sneg / (2 * Spos)) * stepPos (lam i)) =
        -(Sneg / 2) := by
      change ∑ i : κ, lam i * (stepNonpos (lam i) + (Sneg / (2 * Spos)) * stepPos (lam i)) = _
      rw [Finset.sum_congr rfl fun i _ ↦ show lam i * (stepNonpos (lam i) +
            (Sneg / (2 * Spos)) * stepPos (lam i)) =
          lam i * stepNonpos (lam i) + (Sneg / (2 * Spos)) * (lam i * stepPos (lam i)) by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      field_simp [(by linarith : 0 < Spos).ne']; ring
    rw [hdot]; linarith

/-- Every entry of `barDir ε₂ lam` lies in `(0, 1]` under `0 < ε₂` and `∃ i₀, lam i₀ < -ε₂`. -/
theorem barDir_pos_and_le_one {κ : Type*} [Fintype κ] {ε₂ : ℝ} {lam : κ → ℝ}
    (hε₂ : 0 < ε₂) (hneg : ∃ i₀ : κ, lam i₀ < -ε₂) (i : κ) :
    0 < barDir ε₂ lam i ∧ barDir ε₂ lam i ≤ 1 := by
  rw [barDir_def]
  split_ifs with hbr
  · exact ⟨zero_lt_one, le_rfl⟩
  · obtain ⟨_, _, hr_pos, hr_lt⟩ := barDir_ratio_bounds hε₂ hneg hbr
    dsimp only
    by_cases h : lam i ≤ 0
    · rw [stepNonpos_of_nonpos h, stepPos_of_nonpos h, mul_zero, add_zero]
      exact ⟨zero_lt_one, le_rfl⟩
    · rw [stepNonpos_of_pos (not_le.mp h), stepPos_of_pos (not_le.mp h), zero_add, mul_one]
      exact ⟨hr_pos, hr_lt.le⟩

/-- Strict positivity `0 < ‖barDir ε₂ lam‖²` under `0 < ε₂` and `∃ i₀, lam i₀ < -ε₂`. -/
theorem norm_sq_barDir_pos {κ : Type*} [Fintype κ] {ε₂ : ℝ} {lam : κ → ℝ}
    (hε₂ : 0 < ε₂) (hneg : ∃ i₀ : κ, lam i₀ < -ε₂) :
    0 < ‖WithLp.toLp 2 (barDir ε₂ lam)‖ ^ 2 := by
  have ⟨i₀, _⟩ := hneg
  rw [EuclideanSpace.norm_sq_eq]
  have hpos : 0 < ‖WithLp.toLp 2 (barDir ε₂ lam) i₀‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using sq_pos_of_pos (barDir_pos_and_le_one hε₂ hneg i₀).1
  exact hpos.trans_le (Finset.single_le_sum (f := fun i : κ ↦ ‖WithLp.toLp 2 (barDir ε₂ lam) i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

/-- Norm upper bound `‖barDir ε₂ lam‖² ≤ |κ|` (Proposition 7 proof, L1236). -/
theorem norm_sq_barDir_le_card {κ : Type*} [Fintype κ] {ε₂ : ℝ} {lam : κ → ℝ}
    (hε₂ : 0 < ε₂) (hneg : ∃ i₀ : κ, lam i₀ < -ε₂) :
    ‖WithLp.toLp 2 (barDir ε₂ lam)‖ ^ 2 ≤ (Fintype.card κ : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : κ, ‖WithLp.toLp 2 (barDir ε₂ lam) i‖ ^ 2
      ≤ ∑ _i : κ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨hpos, hle⟩ := barDir_pos_and_le_one hε₂ hneg i
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
    _ = (Fintype.card κ : ℝ) := by simp

/-- Lower bound on `barDir_i / ‖barDir‖²` for every active coordinate (Proposition 9 proof,
Eq. `\label{eq:lower d/d^2}`). -/
theorem barDir_div_norm_sq_ge {κ : Type*} [Fintype κ] {ε₂ : ℝ} {lam : κ → ℝ}
    (hε₂ : 0 < ε₂) (hneg : ∃ i₀ : κ, lam i₀ < -ε₂) (i : κ) :
    1 / (Fintype.card κ : ℝ) ≤
        barDir ε₂ lam i / ‖WithLp.toLp 2 (barDir ε₂ lam)‖ ^ 2 ∨
      ε₂ / (2 * (Fintype.card κ : ℝ) * ∑ j : κ, |lam j|) ≤
        barDir ε₂ lam i / ‖WithLp.toLp 2 (barDir ε₂ lam)‖ ^ 2 := by
  have hnorm_pos := norm_sq_barDir_pos hε₂ hneg
  have hnorm_le := norm_sq_barDir_le_card hε₂ hneg
  have hcard_pos : 0 < (Fintype.card κ : ℝ) := hnorm_pos.trans_le hnorm_le
  by_cases hbr : ε₂ / 2 ≤ -(∑ j : κ, lam j)
  · left; rw [show barDir ε₂ lam i = 1 by simp [barDir_def, hbr]]
    exact one_div_le_one_div_of_le hnorm_pos hnorm_le
  · by_cases hi : lam i ≤ 0
    · left; rw [show barDir ε₂ lam i = 1 by
        simp [barDir_def, hbr, stepNonpos_of_nonpos hi, stepPos_of_nonpos hi]]
      exact one_div_le_one_div_of_le hnorm_pos hnorm_le
    · right
      set Sneg := ∑ j : κ, if lam j ≤ 0 then -lam j else 0
      set Spos := ∑ j : κ, if 0 < lam j then lam j else 0
      obtain ⟨hSneg, hSpos, _, _⟩ := barDir_ratio_bounds hε₂ hneg hbr
      rw [show barDir ε₂ lam i = Sneg / (2 * Spos) by
        simp [barDir_def, hbr, stepNonpos_of_pos (not_le.mp hi), stepPos_of_pos (not_le.mp hi),
          Sneg, Spos]]
      have habs_eq : ∑ j : κ, |lam j| = Spos + Sneg := sum_abs_eq_pos_add_neg lam
      have hSpos_pos : 0 < Spos := by linarith
      have hSneg_nn : 0 ≤ Sneg := by linarith
      have habs_pos : 0 < ∑ j : κ, |lam j| := by linarith
      have hratio : ε₂ / (2 * ∑ j : κ, |lam j|) ≤ Sneg / (2 * Spos) :=
        (div_le_div_of_nonneg_right hSneg.le (by positivity)).trans
          (div_le_div_of_nonneg_left hSneg_nn (by positivity) (by linarith))
      calc ε₂ / (2 * (Fintype.card κ : ℝ) * ∑ j : κ, |lam j|)
          = (ε₂ / (2 * ∑ j : κ, |lam j|)) / (Fintype.card κ : ℝ) := by
            field_simp [hcard_pos.ne', habs_pos.ne']
        _ ≤ (Sneg / (2 * Spos)) / (Fintype.card κ : ℝ) :=
            div_le_div_of_nonneg_right hratio hcard_pos.le
        _ ≤ (Sneg / (2 * Spos)) / ‖WithLp.toLp 2 (barDir ε₂ lam)‖ ^ 2 :=
            div_le_div_of_nonneg_left (div_nonneg hSneg_nn (by positivity)) hnorm_pos hnorm_le

/-- `ℓ₁`–`ℓ₂` Cauchy–Schwarz inequality `∑ |lam_j| ≤ √|κ| * ‖lam‖₂`
(Eq. `\label{eq:l1 norm of lambda}`). -/
theorem sum_abs_le_sqrt_card_mul_norm {κ : Type*} [Fintype κ] (lam : κ → ℝ) :
    ∑ j : κ, |lam j| ≤ Real.sqrt (Fintype.card κ : ℝ) * ‖WithLp.toLp 2 lam‖ := by
  have hsq : (∑ j : κ, |lam j|) ^ 2 ≤
      (Real.sqrt (Fintype.card κ : ℝ) * ‖WithLp.toLp 2 lam‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Real.norm_eq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun _ ↦ (1 : ℝ)) (fun j ↦ |lam j|)
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

variable {d n m : ℕ}

/-- Exact descent inner-product identity for the second RSG-NC direction `dirNC2`
(Eq. `\label{eq:Algorithm3 second descent direction}`):
`⟪∇f(x), M_k d_k⟫ = (ε₂ d / n) (λ^(k) ⬝ᵥ barDir ε₂ λ^(k))`. -/
theorem inner_grad_sketch_dirNC2
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ⟪gradient f x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)⟫_ℝ =
      (ε₂ * (d : ℝ) / (n : ℝ)) *
        (lagrangeMultiplier f g ε₀ x P ⬝ᵥ barDir ε₂ (lagrangeMultiplier f g ε₀ x P)) := by
  rw [inner_toLp_eq_dotProduct, dotProduct_mulVec_right, dirNC2_def, yParam_def,
    Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    dotProduct_grad_active_inv, dotProduct_comm]; ring

/-- Active-constraint gradient action on `sketchMatrix P *ᵥ dirNC2`:
`G_kᵀ M_k d_k = -(ε₂ d / n) • barDir ε₂ λ^(k)` (Proposition 9 proof, L1413). -/
theorem activeGradMatrix_transpose_sketch_dirNC2
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}
    (hG : (projectedGram g ε₀ x P).PosDef) :
    (activeGradMatrix g ε₀ x)ᵀ *ᵥ (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P) =
      -((ε₂ * (d : ℝ) / (n : ℝ)) • barDir ε₂ (lagrangeMultiplier f g ε₀ x P)) := by
  rw [dirNC2_def, yParam_def, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, show (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P *
      ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) = projectedGram g ε₀ x P by
        rw [projectedGram_def]; simp only [Matrix.mul_assoc],
    Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.one_mulVec]

/-- Exact squared Euclidean norm of `dirNC2` (Proposition 7 proof, L1204):
`‖dirNC2‖² = (ε₂ d / n)² * (barDir ⬝ᵥ (projectedGram⁻¹ *ᵥ barDir))`. -/
theorem norm_sq_dirNC2_eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}
    (hG : (projectedGram g ε₀ x P).PosDef) :
    ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 =
      (ε₂ * (d : ℝ) / (n : ℝ)) ^ 2 *
        (barDir ε₂ (lagrangeMultiplier f g ε₀ x P) ⬝ᵥ
          ((projectedGram g ε₀ x P)⁻¹ *ᵥ barDir ε₂ (lagrangeMultiplier f g ε₀ x P))) := by
  rw [dirNC2_def, yParam_def, WithLp.toLp_neg, norm_neg, Matrix.mulVec_smul, WithLp.toLp_smul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_active_inv hG]

end BarDirAndDirNC2

/-! ### 5. Nonactive Quadratic Feasibility Helper -/

section NonactiveQuadraticHelper

/-- **Nonactive quadratic feasibility bound** (Eq. `\label{eq:feasibility direction1 not Ik}`):
if `gval ≤ ug < 0`, `gStar ≤ ug`, `gnorm ≤ Ug`, `0 < Lg`, `0 < Ug`, and
`0 ≤ z ≤ (-2 * ug) / (Ug + √(Ug² - 2 * Lg * gStar))`, then
`gval + gnorm * z + (Lg / 2) * z ^ 2 ≤ 0`. -/
theorem nonactive_quadratic_nonpos_of_le {Lg Ug ug gStar gval gnorm z : ℝ}
    (hLg : 0 < Lg) (hUg : 0 < Ug) (hug : ug < 0) (hgStar : gStar ≤ ug)
    (hgval : gval ≤ ug) (hgnorm : gnorm ≤ Ug)
    (hz0 : 0 ≤ z) (hz : z ≤ (-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))) :
    gval + gnorm * z + (Lg / 2) * z ^ 2 ≤ 0 := by
  set D := Real.sqrt (Ug ^ 2 - 2 * Lg * ug)
  have hD_le : D ≤ Real.sqrt (Ug ^ 2 - 2 * Lg * gStar) := Real.sqrt_le_sqrt (by nlinarith)
  have hD_sq : D ^ 2 = Ug ^ 2 - 2 * Lg * ug := Real.sq_sqrt (by nlinarith)
  have hden_pos : 0 < Ug + D := by linarith [Real.sqrt_nonneg (Ug ^ 2 - 2 * Lg * ug)]
  set zmax := (-Ug + D) / Lg
  have hz_le : z ≤ zmax :=
    (hz.trans (div_le_div_of_nonneg_left (by linarith) hden_pos (by linarith))).trans_eq
      (by dsimp only [zmax]; rw [div_eq_div_iff hden_pos.ne' hLg.ne']; nlinarith [hD_sq])
  have hquad_zero : ug + Ug * zmax + (Lg / 2) * zmax ^ 2 = 0 := by
    dsimp only [zmax]; field_simp [hLg.ne']; nlinarith [hD_sq]
  have hsq : z ^ 2 ≤ zmax ^ 2 := by nlinarith [hz0.trans hz_le]
  nlinarith

end NonactiveQuadraticHelper

end Papers.arxiv_2307_03335
