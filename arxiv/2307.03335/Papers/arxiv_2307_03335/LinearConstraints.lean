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
# Linear-Constraint Single-Step Descent and Feasibility Analysis for RSG-LC

Deterministic linear-algebra identities for `projZ`, `lagrangeMultiplier`, and `dirLC1`/`dirLC2`,
deterministic single-step objective-decrease and affine-feasibility bounds, and probabilistic
Propositions 1–4 of Section 3 of Nozawa, Poirion, and Takeda (`arXiv:2307.03335`).

## Source correspondence & errata

Read against `main.tex` (`arXiv:2307.03335`), Section 3.2–3.4:
Propositions 1–4 and Eqs.,,,,.
In `arXiv:2307.03335`, Propositions 1, 2, and 4 apply fixed-vector Lemma 1 to `P_k`-dependent
vectors; `prop_dec_obj_lc1`, `prop_dec_obj_lc2`, and `prop_feasibility_lc2` use Gaussian subspace
embeddings (`9 ^ d`, `9 ^ |A(x)|`, rate `johnsonConst / 4`), while `prop_feasibility_lc1` achieves
the exact Proposition 3 bound (with `ε` for the typo `ε₁`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2307_03335

/-! ### 1. Deterministic Linear Algebra for RSG-LC -/

section DeterministicAlgebra

variable {d n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ : ℝ}
  {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}

private lemma toLp_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; simp only [dotProduct, sq]

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι)
    (v : ι → ℝ) : ⟪u, WithLp.toLp 2 v⟫_ℝ = u.ofLp ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ) : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, toLp_norm_sq_eq_dotProduct]

private lemma norm_sq_sketchMatrix_mulVec (P : Matrix (Fin d) (Fin n) ℝ) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ u)‖ ^ 2 =
      (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 := by
  rw [sketchMatrix_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    one_div, inv_pow, ← one_div]

private lemma norm_sq_sketchMatrix_transpose_mulVec (P : Matrix (Fin d) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ v)‖ ^ 2 =
      (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (P *ᵥ v)‖ ^ 2 := by
  rw [sketchMatrix_transpose_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, one_div, inv_pow, ← one_div]

private lemma projectedGram_inv_transpose (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ((projectedGram g ε₀ x P)⁻¹)ᵀ = (projectedGram g ε₀ x P)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,
    (Matrix.isHermitian_iff_isSymm.mp (projectedGram_isHermitian g ε₀ x P)).eq]

private lemma dirLC2_eq_zero_of_posPart_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : posPartVec (-lagrangeMultiplier f g ε₀ x P) = 0) : dirLC2 f g ε₀ x P = 0 := by
  rw [dirLC2_def, h, Matrix.mulVec_zero, smul_zero, neg_zero]

private lemma activeGradMatrix_transpose_mul_sketch_mul_projZ
    (hG : (projectedGram g ε₀ x P).PosDef) :
    (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P * projZ g ε₀ x P = 0 := by
  rw [projZ_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  conv_lhs =>
    rw [← Matrix.one_mul ((activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P),
      ← Matrix.mul_nonsing_inv (projectedGram g ε₀ x P)
        ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
  simp only [projectedGram_def, Matrix.mul_assoc]

/-- The orthogonal projection matrix `Z_k = projZ g ε₀ x P` is symmetric. -/
theorem projZ_isSymm (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    (projZ g ε₀ x P)ᵀ = projZ g ε₀ x P := by
  rw [projZ_def, Matrix.transpose_sub, Matrix.transpose_one]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, projectedGram_inv_transpose,
    Matrix.mul_assoc]

/-- Under positive-definiteness of `projectedGram`, `Z_k = projZ g ε₀ x P` is idempotent. -/
theorem projZ_mul_projZ (hG : (projectedGram g ε₀ x P).PosDef) :
    projZ g ε₀ x P * projZ g ε₀ x P = projZ g ε₀ x P := by
  conv_lhs => arg 1; rw [projZ_def]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self]
  have h := activeGradMatrix_transpose_mul_sketch_mul_projZ hG
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]

/-- Algebraic identity `Z_k M_kᵀ ∇ f(x) = M_kᵀ (∇ f(x) + G_k λ^(k))`. -/
theorem projZ_mulVec_grad_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) =
      (sketchMatrix P)ᵀ *ᵥ
        ((gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ lagrangeMultiplier f g ε₀ x P) := by
  rw [projZ_def, lagrangeMultiplier_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_neg, sub_eq_add_neg]
  congr 1; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Identification of the first RSG-LC direction with `-Z_k M_kᵀ ∇ f(x)`. -/
theorem dirLC1_eq_neg_projZ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    dirLC1 f g ε₀ x P = -(projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) := by
  rw [dirLC1_def, projZ_mulVec_grad_eq]

/-- Quadratic-form identity `(M_kᵀ ∇ f(x)) ⬝ᵥ (Z_k M_kᵀ ∇ f(x)) = ‖Z_k M_kᵀ ∇ f(x)‖₂²`. -/
theorem dotProduct_grad_projZ_eq_norm_sq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp) ⬝ᵥ
        (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)) =
      ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
  let u := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  calc u ⬝ᵥ (projZ g ε₀ x P *ᵥ u)
      = u ⬝ᵥ ((projZ g ε₀ x P * projZ g ε₀ x P) *ᵥ u) := by rw [projZ_mul_projZ hG]
    _ = (projZ g ε₀ x P *ᵥ u) ⬝ᵥ (projZ g ε₀ x P *ᵥ u) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          projZ_isSymm]
    _ = ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ u)‖ ^ 2 := (toLp_norm_sq_eq_dotProduct _).symm

/-- Pythagorean decomposition `‖M_kᵀ ∇ f(x)‖₂² = ‖M_kᵀ G_k λ^(k)‖₂² + ‖Z_k M_kᵀ ∇ f(x)‖₂²`
(Eq. `\label{eq:orthogonal projection norm}`). -/
theorem norm_sq_sketch_grad_eq_add (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2
          (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ lagrangeMultiplier f g ε₀ x P)‖ ^ 2 +
        ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
  set u := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  set a := ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ lagrangeMultiplier f g ε₀ x P
  set z := projZ g ε₀ x P *ᵥ u
  have hu : u = z - a := by
    rw [show z = u + a by rw [show z = projZ g ε₀ x P *ᵥ u from rfl, projZ_mulVec_grad_eq,
      Matrix.mulVec_add, Matrix.mulVec_mulVec], add_sub_cancel_right]
  have horth : a ⬝ᵥ z = 0 := by
    rw [show a = _ *ᵥ _ from rfl, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      show z = projZ g ε₀ x P *ᵥ u from rfl, Matrix.mulVec_mulVec,
      activeGradMatrix_transpose_mul_sketch_mul_projZ hG, Matrix.zero_mulVec, zero_dotProduct]
  rw [toLp_norm_sq_eq_dotProduct, toLp_norm_sq_eq_dotProduct, toLp_norm_sq_eq_dotProduct, hu,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm z a, horth]; ring

/-- Nonexpansiveness of the orthogonal projection `Z_k` on `M_kᵀ ∇ f(x)`. -/
theorem norm_projZ_mulVec_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ≤
      ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith [norm_sq_sketch_grad_eq_add f hG,
      sq_nonneg ‖WithLp.toLp 2
        (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ lagrangeMultiplier f g ε₀ x P)‖])

/-- Quadratic-form upper bound `(λ^(k))ᵀ (G_kᵀ M_k M_kᵀ G_k) λ^(k) ≤ ‖M_kᵀ ∇ f(x)‖₂²`. -/
theorem dotProduct_lam_projectedGram_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    lagrangeMultiplier f g ε₀ x P ⬝ᵥ
        (projectedGram g ε₀ x P *ᵥ lagrangeMultiplier f g ε₀ x P) ≤
      ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 := by
  rw [projectedGram_eq_transpose_mul, dotProduct_transpose_mul_self]
  linarith [norm_sq_sketch_grad_eq_add f hG,
    sq_nonneg ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖]

/-- Tangency of the first RSG-LC search direction to active constraints: `G_kᵀ M_k d_k = 0`. -/
theorem activeGradMatrix_transpose_sketch_dirLC1_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    (activeGradMatrix g ε₀ x)ᵀ *ᵥ (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P) = 0 := by
  rw [dirLC1_eq_neg_projZ, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, activeGradMatrix_transpose_mul_sketch_mul_projZ hG, Matrix.zero_mulVec,
    neg_zero]

/-- Active-constraint directional derivative for `dirLC2`: `G_kᵀ M_k d_k = -(d / n) [-λ^(k)]_+`. -/
theorem activeGradMatrix_transpose_sketch_dirLC2 (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    (activeGradMatrix g ε₀ x)ᵀ *ᵥ (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P) =
      -(((d : ℝ) / (n : ℝ)) • posPartVec (-lagrangeMultiplier f g ε₀ x P)) := by
  rw [dirLC2_def, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hmul : (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P *
      ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹) = 1 :=
    (by simp only [projectedGram_def, Matrix.mul_assoc] :
      _ = projectedGram g ε₀ x P * (projectedGram g ε₀ x P)⁻¹).trans
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit))
  rw [hmul, Matrix.one_mulVec]

/-- Directional derivative of `f` along `dirLC2`:
`⟪∇ f(x), M_k d_k⟫_ℝ = -(d / n) ‖[-λ^(k)]_+‖₂²`
(Eq. `\label{eq:descent direction2 in Algorithm2}`). -/
theorem inner_grad_sketch_dirLC2 (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    ⟪gradient f x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)⟫_ℝ =
      -((d : ℝ) / (n : ℝ)) *
        ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2 := by
  rw [inner_toLp_eq_dotProduct, dirLC2_def, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  have htrans : (sketchMatrix P *
        ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹))ᵀ *ᵥ
      (gradient f x).ofLp = -lagrangeMultiplier f g ε₀ x P := by
    rw [lagrangeMultiplier_def, neg_neg]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, projectedGram_inv_transpose,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [htrans, neg_dotProduct, dotProduct_posPartVec_neg]; ring

/-- Exact squared Euclidean norm of `dirLC2` (Eq. `\label{eq:norm_dk}`). -/
theorem norm_sq_dirLC2_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef) :
    ‖WithLp.toLp 2 (dirLC2 f g ε₀ x P)‖ ^ 2 =
      ((d : ℝ) / (n : ℝ)) ^ 2 *
        (posPartVec (-lagrangeMultiplier f g ε₀ x P) ⬝ᵥ
          ((projectedGram g ε₀ x P)⁻¹ *ᵥ posPartVec (-lagrangeMultiplier f g ε₀ x P))) := by
  let A := (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹
  have hAtA : Aᵀ * A = (projectedGram g ε₀ x P)⁻¹ := by
    calc Aᵀ * A = (projectedGram g ε₀ x P)⁻¹ *
          (projectedGram g ε₀ x P * (projectedGram g ε₀ x P)⁻¹) := by
          simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose,
            projectedGram_inv_transpose]
          simp only [projectedGram_def, Matrix.mul_assoc]
      _ = (projectedGram g ε₀ x P)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
            Matrix.mul_one]
  rw [dirLC2_def, WithLp.toLp_neg, norm_neg, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← dotProduct_transpose_mul_self A, hAtA]

/-- Upper bound `‖λ^(k)‖₂² ≤ ‖M_kᵀ ∇ f(x)‖₂² / λ_min(G_kᵀ M_k M_kᵀ G_k)`
(Eq. `\label{eq:upper bound of lambda}`). -/
theorem norm_sq_lagrangeMultiplier_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}]
    (hG : (projectedGram g ε₀ x P).PosDef) :
    ‖WithLp.toLp 2 (lagrangeMultiplier f g ε₀ x P)‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 /
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue := by
  have hquad := (projectedGram_isHermitian g ε₀ x P).minEigenvalue_mul_dotProduct_le
    (lagrangeMultiplier f g ε₀ x P)
  rw [← toLp_norm_sq_eq_dotProduct] at hquad
  rw [le_div_iff₀ hG.minEigenvalue_pos]
  linarith [hquad.trans (dotProduct_lam_projectedGram_le f hG)]

/-- Deterministic Gram positive-definiteness and minimum-eigenvalue lower bound
(Eq. `\label{eq:eig_linear}`). -/
theorem projectedGram_posDef_and_minEigenvalue_ge (hd : 0 < d) (hn : 0 < n) {ε : ℝ}
    (hε1 : ε < 1) (hlicq : HasActiveLICQ g ε₀ d x)
    (hemb : ∀ w : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ,
      (1 - ε) * ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w)‖ ^ 2 ≤
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * activeGradMatrix g ε₀ x) *ᵥ w)‖ ^ 2) :
    (projectedGram g ε₀ x P).PosDef ∧
      ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
        ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * (activeGram_isHermitian g ε₀ x).minEigenvalue ≤
          (projectedGram_isHermitian g ε₀ x P).minEigenvalue := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hscale : 0 < (d : ℝ) * (1 - ε) / (n : ℝ) ^ 2 := by positivity
  have hquad : ∀ w, ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * (w ⬝ᵥ (activeGram g ε₀ x *ᵥ w)) ≤
      w ⬝ᵥ (projectedGram g ε₀ x P *ᵥ w) := fun w ↦ by
    rw [activeGram_def, dotProduct_transpose_mul_self, projectedGram_eq_smul_gram,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self]
    exact (mul_le_mul_of_nonneg_left (hemb w)
      (by positivity : (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) ^ 2)).trans_eq
      (by field_simp [hd_real.ne', hn_real.ne']) |>.trans' (le_of_eq (by ring))
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨projectedGram_isHermitian g ε₀ x P,
    fun w hw ↦ by
      have hact : 0 < w ⬝ᵥ (activeGram g ε₀ x *ᵥ w) := by
        simpa only [star_trivial] using
          (Matrix.posDef_iff_dotProduct_mulVec.mp (activeGram_posDef_of_licq hlicq)).2 hw
      simpa only [star_trivial] using (mul_pos hscale hact).trans_le (hquad w)⟩, ?_⟩
  intro _
  set hΓ := projectedGram_isHermitian g ε₀ x P
  obtain ⟨i, hi⟩ := hΓ.isLeast_range_eigenvalues_minEigenvalue.1
  set w := (hΓ.eigenvectorBasis i).ofLp
  have hwnorm : w ⬝ᵥ w = 1 := by
    rw [← toLp_norm_sq_eq_dotProduct]; change ‖hΓ.eigenvectorBasis i‖ ^ 2 = 1
    rw [hΓ.eigenvectorBasis.norm_eq_one i, one_pow]
  have hw_eig : w ⬝ᵥ (projectedGram g ε₀ x P *ᵥ w) = hΓ.minEigenvalue := by
    rw [hΓ.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hwnorm, mul_one, hi]
  have hlow : (activeGram_isHermitian g ε₀ x).minEigenvalue ≤ w ⬝ᵥ (activeGram g ε₀ x *ᵥ w) := by
    simpa only [hwnorm, mul_one] using
      (activeGram_isHermitian g ε₀ x).minEigenvalue_mul_dotProduct_le w
  exact (mul_le_mul_of_nonneg_left hlow hscale.le).trans ((hquad w).trans_eq hw_eig)

/-- Squared-norm upper bound for `dirLC2` under a minimum-eigenvalue lower bound
(Eq. `\label{eq:norm of second direction}`). -/
theorem norm_sq_dirLC2_le (hd : 0 < d) (hn : 0 < n) {ε lamStar : ℝ}
    (hε1 : ε < 1) (hlam_pos : 0 < lamStar) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue) :
    ‖WithLp.toLp 2 (dirLC2 f g ε₀ x P)‖ ^ 2 ≤
      ((d : ℝ) / ((1 - ε) * lamStar)) *
        ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2 := by
  by_cases hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}
  · have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hinv_le := inv_anti₀ (by positivity : 0 < ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar) hmin
    have hquad := (hG.inv_dotProduct_bounds (posPartVec (-lagrangeMultiplier f g ε₀ x P))).2
    rw [← toLp_norm_sq_eq_dotProduct] at hquad; rw [norm_sq_dirLC2_eq f hG]
    exact (mul_le_mul_of_nonneg_left
      (hquad.trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))) (sq_nonneg _)).trans_eq
      (by field_simp [hd_real.ne', hn_real.ne', h1ε.ne', hlam_pos.ne'])
  · have : IsEmpty {i : Fin m // i ∈ activeSet g ε₀ x} := not_nonempty_iff.mp hne
    have hzero : posPartVec (-lagrangeMultiplier f g ε₀ x P) = 0 := Subsingleton.elim _ _
    simp [dirLC2_eq_zero_of_posPart_eq_zero hzero, hzero]

end DeterministicAlgebra

/-! ### 2. Deterministic Single-Step Decrease and Feasibility Bounds -/

section DeterministicSingleStep

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ : ℝ}
  {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}

private lemma inner_sketchMatrix_mulVec_le (u : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin d) (Fin n) ℝ) (w : Fin d → ℝ) :
    ⟪u, WithLp.toLp 2 (sketchMatrix P *ᵥ w)⟫_ℝ ≤
      ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ u.ofLp)‖ * ‖WithLp.toLp 2 w‖ := by
  rw [inner_toLp_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← inner_toLp_eq_dotProduct (WithLp.toLp 2 _)]
  exact real_inner_le_norm _ _

private lemma norm_sq_sketchMatrix_transpose_le_of_jl {ε : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hjl : ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * (d : ℝ) * ‖v‖ ^ 2) :
    ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ v.ofLp)‖ ^ 2 ≤
      ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sq_sketchMatrix_transpose_mulVec]
  exact (mul_le_mul_of_nonneg_left hjl (by positivity)).trans_eq (by ring)

private lemma lipschitz_step_le {L α : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (v : EuclideanSpace ℝ (Fin n)) :
    f (x + α • v) ≤ f x + α * ⟪gradient f x, v⟫_ℝ + L / 2 * α ^ 2 * ‖v‖ ^ 2 := by
  have h := hf.apply_le_add_inner_add_div_norm_sq x (x + α • v)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

private lemma norm_sq_sketchMatrix_le_of_row (hn : 0 < n) {ε : ℝ} {u : Fin d → ℝ}
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 ≤ (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ u)‖ ^ 2 ≤ ((1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 u‖ ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [norm_sq_sketchMatrix_mulVec]
  exact (mul_le_mul_of_nonneg_left hrow (by positivity)).trans_eq (by field_simp [hn_real.ne'])

private lemma inactive_affine_le_zero {i : Fin m} {α c : ℝ} {w : Fin d → ℝ}
    (haff : IsAffineConstraint (g i)) (hgi : g i x ≤ 0) (hi : i ∉ activeSet g ε₀ x)
    (hα0 : 0 ≤ α)
    (hprod : ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient (g i) x).ofLp)‖ * ‖WithLp.toLp 2 w‖ ≤
      c * ‖gradient (g i) x‖)
    (hstep : α * (c * ‖gradient (g i) x‖) ≤ ε₀ * ‖gradient (g i) x‖) :
    g i (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ w)) ≤ 0 := by
  rw [haff.apply_add_eq, inner_smul_right]
  have hlt : ε₀ * ‖gradient (g i) x‖ < max 0 (-g i x) := by
    simpa only [mem_activeSet_iff, not_le] using hi
  rw [max_eq_right (neg_nonneg.mpr hgi)] at hlt
  linarith [mul_le_mul_of_nonneg_left
    ((inner_sketchMatrix_mulVec_le (gradient (g i) x) P w).trans hprod) hα0]

/-- Deterministic single-step objective decrease for `dirLC1` (Proposition 1 core). -/
theorem dec_obj_lc1_of_good (hn : 0 < n) {L ε α : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hrow :
      ‖WithLp.toLp 2
          (Pᵀ *ᵥ (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)))‖ ^ 2 ≤
        (1 + ε) * (n : ℝ) *
          ‖WithLp.toLp 2
            (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2) :
    f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)) ≤
      f x - (α - L * α ^ 2 * (1 + ε) / (2 * (n : ℝ))) *
        ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
  set z := projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)
  have hdesc := lipschitz_step_le (x := x) (α := α) hf
    (WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P))
  have hinner : ⟪gradient f x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)⟫_ℝ =
      -‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [inner_toLp_eq_dotProduct, dirLC1_eq_neg_projZ, Matrix.mulVec_neg, dotProduct_neg,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_grad_projZ_eq_norm_sq f hG]
  have hrow' : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirLC1 f g ε₀ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ ^ 2 := by
    simpa only [dirLC1_eq_neg_projZ, Matrix.mulVec_neg, WithLp.toLp_neg, norm_neg] using hrow
  have hnorm_v : ‖WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)‖ ^ 2 ≤
      ((1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 z‖ ^ 2 := by
    simpa only [dirLC1_eq_neg_projZ, WithLp.toLp_neg, norm_neg] using
      norm_sq_sketchMatrix_le_of_row hn hrow'
  have hquad := (mul_le_mul_of_nonneg_left hnorm_v
    (mul_nonneg (div_nonneg hf.nonneg (by norm_num)) (sq_nonneg α))).trans_eq
    (show L / 2 * α ^ 2 * (((1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 z‖ ^ 2) =
      (L * α ^ 2 * (1 + ε) / (2 * (n : ℝ))) * ‖WithLp.toLp 2 z‖ ^ 2 by ring)
  rw [hinner] at hdesc; linarith

/-- Deterministic single-step objective decrease for `dirLC2` (Proposition 2 core). -/
theorem dec_obj_lc2_of_good (hd : 0 < d) (hn : 0 < n) {L ε lamStar α : ℝ}
    (hε1 : ε < 1) (hlam_pos : 0 < lamStar)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirLC2 f g ε₀ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirLC2 f g ε₀ x P)‖ ^ 2) :
    f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)) ≤
      f x - ((d : ℝ) / (n : ℝ)) * (α - L * α ^ 2 * (1 + ε) / (2 * (1 - ε) * lamStar)) *
        ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  by_cases hvp : posPartVec (-lagrangeMultiplier f g ε₀ x P) = 0
  · simp [dirLC2_eq_zero_of_posPart_eq_zero hvp, hvp]
  · have hd2_pos : 0 < ‖WithLp.toLp 2 (dirLC2 f g ε₀ x P)‖ ^ 2 := by
      rw [norm_sq_dirLC2_eq f hG]
      have hvp_pos : 0 < posPartVec (-lagrangeMultiplier f g ε₀ x P) ⬝ᵥ
          ((projectedGram g ε₀ x P)⁻¹ *ᵥ posPartVec (-lagrangeMultiplier f g ε₀ x P)) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hG.inv).2 hvp
      exact mul_pos (sq_pos_of_pos (div_pos (Nat.cast_pos.mpr hd) hn_real)) hvp_pos
    have h1pe_nonneg : 0 ≤ 1 + ε := by
      by_contra hneg; push Not at hneg
      linarith [sq_nonneg ‖WithLp.toLp 2 (Pᵀ *ᵥ dirLC2 f g ε₀ x P)‖,
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hn_real) hd2_pos]
    have hdesc := lipschitz_step_le (x := x) (α := α) hf
      (WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P))
    have hnorm_v := (norm_sq_sketchMatrix_le_of_row hn hrow).trans
      (mul_le_mul_of_nonneg_left (norm_sq_dirLC2_le hd hn hε1 hlam_pos f hG hmin)
        (div_nonneg h1pe_nonneg hn_real.le))
    have hquad := (mul_le_mul_of_nonneg_left hnorm_v
      (mul_nonneg (div_nonneg hf.nonneg (by norm_num)) (sq_nonneg α))).trans_eq
      (show L / 2 * α ^ 2 * (((1 + ε) / (n : ℝ)) * (((d : ℝ) / ((1 - ε) * lamStar)) *
            ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2)) =
        ((d : ℝ) / (n : ℝ)) * (L * α ^ 2 * (1 + ε) / (2 * (1 - ε) * lamStar)) *
          ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2 by
        field_simp [hn_real.ne', h1me.ne', hlam_pos.ne'])
    rw [inner_grad_sketch_dirLC2] at hdesc; linarith

/-- Deterministic single-step affine feasibility along `dirLC1` (Proposition 3 core). -/
theorem feasibility_lc1_of_good (hd : 0 < d) (hn : 0 < n) {ε Uf α : ℝ}
    (hε0 : 0 < ε) (hUf_pos : 0 < Uf) (hUf : ‖gradient f x‖ ≤ Uf)
    (haff : ∀ i : Fin m, IsAffineConstraint (g i))
    (hfeas : x ∈ feasibleSet g) (hG : (projectedGram g ε₀ x P).PosDef)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2)
    (hjl_g : ∀ i : Fin m, i ∉ activeSet g ε₀ x →
      ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
        (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ (ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ)))) :
    x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P) ∈ feasibleSet g := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  rw [mem_feasibleSet_iff] at hfeas ⊢; intro i
  by_cases hi : i ∈ activeSet g ε₀ x
  · rw [(haff i).apply_add_eq, inner_smul_right]
    have hact := activeGradMatrix_transpose_mulVec_apply g ε₀ x
      (WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)) ⟨i, hi⟩
    rw [show (WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)).ofLp = _ from rfl,
      activeGradMatrix_transpose_sketch_dirLC1_eq_zero f hG] at hact
    rw [← hact, Pi.zero_apply, mul_zero, add_zero]; exact hfeas i
  · have hproj : ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ ≤
        ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ := by
      rw [dirLC1_eq_neg_projZ, WithLp.toLp_neg, norm_neg]; exact norm_projZ_mulVec_le f hG
    have hd1_sq : ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ ^ 2 ≤
        ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Uf ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hproj 2).trans
        ((norm_sq_sketchMatrix_transpose_le_of_jl hjl_f).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUf 2) (by positivity)))
    refine inactive_affine_le_zero (c := ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Uf)
      (haff i) (hfeas i) hi hα0 ?_
      ((mul_le_mul_of_nonneg_right hα1 (by positivity)).trans_eq
        (by field_simp [hd_real.ne', hn_real.ne', h1pe.ne', hUf_pos.ne']))
    refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp ?_
    rw [mul_pow]
    exact (mul_le_mul (norm_sq_sketchMatrix_transpose_le_of_jl (hjl_g i hi)) hd1_sq
      (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- Deterministic single-step affine feasibility along `dirLC2` (Proposition 4 core). -/
theorem feasibility_lc2_of_good (hd : 0 < d) (hn : 0 < n) {ε Uf lamStar α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hUf_pos : 0 < Uf) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (haff : ∀ i : Fin m, IsAffineConstraint (g i))
    (hfeas : x ∈ feasibleSet g) (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2)
    (hjl_g : ∀ i : Fin m, i ∉ activeSet g ε₀ x →
      ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
        (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2)
    (hα0 : 0 ≤ α)
    (hα1 : α ≤ ((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀) :
    x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P) ∈ feasibleSet g := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  rw [mem_feasibleSet_iff] at hfeas ⊢; intro i
  by_cases hi : i ∈ activeSet g ε₀ x
  · rw [(haff i).apply_add_eq, inner_smul_right]
    have hact := activeGradMatrix_transpose_mulVec_apply g ε₀ x
      (WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)) ⟨i, hi⟩
    rw [show (WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)).ofLp = _ from rfl,
      activeGradMatrix_transpose_sketch_dirLC2 f hG] at hact
    have hnonpos : ⟪gradient (g i) x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)⟫_ℝ ≤ 0 :=
      by
        rw [← hact, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg hd_real.le hn_real.le) (posPartVec_nonneg _ _))
    nlinarith [hfeas i]
  · by_cases hne : Nonempty {j : Fin m // j ∈ activeSet g ε₀ x}
    · have hnum := (norm_sq_sketchMatrix_transpose_le_of_jl hjl_f).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUf 2) (by positivity))
      have hlam_sq : ‖WithLp.toLp 2 (lagrangeMultiplier f g ε₀ x P)‖ ^ 2 ≤
          ((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2 :=
        (norm_sq_lagrangeMultiplier_le f hG).trans
          ((div_le_div₀ (by positivity) hnum (by positivity) hmin).trans_eq
            (by field_simp [hd_real.ne', hn_real.ne', h1me.ne', hlam_pos.ne']))
      have hpos_le : ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2 ≤
          ‖WithLp.toLp 2 (lagrangeMultiplier f g ε₀ x P)‖ ^ 2 := by
        simpa only [WithLp.toLp_neg, norm_neg] using
          norm_sq_posPartVec_le (-lagrangeMultiplier f g ε₀ x P)
      have hd2_sq : ‖WithLp.toLp 2 (dirLC2 f g ε₀ x P)‖ ^ 2 ≤
          ((d : ℝ) * (1 + ε) / ((1 - ε) * lamStar) ^ 2) * Uf ^ 2 :=
        (norm_sq_dirLC2_le hd hn hε1 hlam_pos f hG hmin).trans
          ((mul_le_mul_of_nonneg_left (hpos_le.trans hlam_sq) (by positivity)).trans_eq
            (by field_simp [h1me.ne', hlam_pos.ne']))
      refine inactive_affine_le_zero
        (c := ((d : ℝ) / (n : ℝ)) * (((1 + ε) * Uf) / ((1 - ε) * lamStar)))
        (haff i) (hfeas i) hi hα0 ?_
        ((mul_le_mul_of_nonneg_right hα1 (by positivity)).trans_eq
          (by field_simp [hd_real.ne', hn_real.ne', h1pe.ne', h1me.ne', hUf_pos.ne', hlam_pos.ne']))
      refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp ?_
      rw [mul_pow]
      exact (mul_le_mul (norm_sq_sketchMatrix_transpose_le_of_jl (hjl_g i hi)) hd2_sq
        (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp [hn_real.ne', h1me.ne', hlam_pos.ne'])
    · have : IsEmpty {j : Fin m // j ∈ activeSet g ε₀ x} := not_nonempty_iff.mp hne
      have hzero : posPartVec (-lagrangeMultiplier f g ε₀ x P) = 0 := Subsingleton.elim _ _
      simp [dirLC2_eq_zero_of_posPart_eq_zero hzero, hfeas i]

end DeterministicSingleStep

/-! ### 3. Probabilistic Propositions 1–4 -/

section ProbabilisticPropositions

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}

private def badRowSet (d n : ℕ) (ε : ℝ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ¬ ∀ u : EuclideanSpace ℝ (Fin d),
    (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
      (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}

private def badColSet (d : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ¬ ∀ w : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ,
    (1 - ε) * ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w)‖ ^ 2 ≤
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * activeGradMatrix g ε₀ x) *ᵥ w)‖ ^ 2 ∧
      (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * activeGradMatrix g ε₀ x) *ᵥ w)‖ ^ 2 ≤
        (1 + ε) * ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w)‖ ^ 2}

private def badVecSet (d : ℕ) (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 < (1 - ε) * (d : ℝ) * ‖v‖ ^ 2 ∨
    (1 + ε) * (d : ℝ) * ‖v‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2}

private def badGradSet (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  badVecSet d ε (gradient f x) ∪
    ⋃ i ∈ (Finset.univ \ activeSet g ε₀ x), badVecSet d ε (gradient (g i) x)

private lemma one_sub_add_le_measureReal_of_compl_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s a b : Set α} {pa pb : ℝ}
    (hsub : sᶜ ⊆ a ∪ b) (ha : μ.real a ≤ pa) (hb : μ.real b ≤ pb) : 1 - pa - pb ≤ μ.real s := by
  have huniv : (1 : ℝ) ≤ μ.real s + μ.real sᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self s]; exact measureReal_union_le s sᶜ
  have hbad : μ.real sᶜ ≤ pa + pb :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le a b).trans (add_le_add ha hb))
  linarith

private lemma row_bound_of_not_mem_badRowSet (hn : 0 < n) {ε : ℝ}
    {P : Matrix (Fin d) (Fin n) ℝ} (h : P ∉ badRowSet d n ε) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 ≤ (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2 := by
  simp only [badRowSet, Set.mem_ofPred_eq, not_not] at h
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left (h (WithLp.toLp 2 u)).2 hn_real.le
  rw [show (n : ℝ) * ((1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2) =
    ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 by field_simp [hn_real.ne']] at hmul
  linarith

private lemma jl_of_not_mem_badGradSet {ε₀ ε : ℝ} {P : Matrix (Fin d) (Fin n) ℝ}
    (h : P ∉ badGradSet d f g ε₀ ε x) :
    ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤ (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2 ∧
      ∀ i : Fin m, i ∉ activeSet g ε₀ x →
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
          (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 := by
  simp only [badGradSet, badVecSet, mem_union, not_or, mem_iUnion, exists_prop, Set.mem_ofPred_eq,
    not_exists, not_and, not_lt, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
  exact ⟨h.1.2, fun i hi ↦ (h.2 i hi).2⟩

private lemma projectedGram_good_of_not_mem_badColSet (hd : 0 < d) (hn : 0 < n)
    {ε₀ ε lamStar : ℝ} (hε1 : ε < 1) {P : Matrix (Fin d) (Fin n) ℝ}
    (hlicq : HasActiveLICQ g ε₀ d x)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hcol : P ∉ badColSet d g ε₀ ε x) :
    (projectedGram g ε₀ x P).PosDef ∧
      ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
        ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
          (projectedGram_isHermitian g ε₀ x P).minEigenvalue := by
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  simp only [badColSet, Set.mem_ofPred_eq, not_not] at hcol
  obtain ⟨hG, hminP⟩ :=
    projectedGram_posDef_and_minEigenvalue_ge hd hn hε1 hlicq (fun w ↦ (hcol w).1)
  exact ⟨hG, (mul_le_mul_of_nonneg_left hmin (by positivity)).trans hminP⟩

private lemma measureReal_badColSet_le (hd : 1 ≤ d) {ε₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stdGaussianMatrix d n).real (badColSet d g ε₀ ε x) ≤
      2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
        Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by
  simpa only [badColSet, Fintype.card_coe] using
    ProbabilityTheory.measureReal_mulVec_mul_stdGaussianMatrix_bad_le hd hε0 hε1
      (activeGradMatrix g ε₀ x)

private lemma measureReal_badGradSet_le {ε₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stdGaussianMatrix d n).real (badGradSet d f g ε₀ ε x) ≤
      2 * ((m - (activeSet g ε₀ x).card + 1 : ℕ) : ℝ) *
        Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) := by
  let inactive : Finset (Fin m) := Finset.univ \ activeSet g ε₀ x
  have hcard : inactive.card = m - (activeSet g ε₀ x).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hbadInact : (stdGaussianMatrix d n).real (⋃ i ∈ inactive, badVecSet d ε (gradient (g i) x)) ≤
      (inactive.card : ℝ) *
        (2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ))) := by
    calc (stdGaussianMatrix d n).real (⋃ i ∈ inactive, badVecSet d ε (gradient (g i) x))
        ≤ ∑ i ∈ inactive, (stdGaussianMatrix d n).real (badVecSet d ε (gradient (g i) x)) :=
          measureReal_biUnion_finset_le inactive (fun i ↦ badVecSet d ε (gradient (g i) x))
      _ ≤ ∑ _i ∈ inactive, (2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦
            ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d hε0 hε1
              (gradient (g i) x)
      _ = (inactive.card : ℝ) *
          (2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d hε0 hε1
        (gradient f x)) hbadInact).trans_eq (by rw [hcard, Nat.cast_add, Nat.cast_one]; ring))

/-- Under `HasActiveLICQ` and `1 ≤ n`, `projectedGram g ε₀ x P` is a.s. positive definite. -/
theorem measureReal_not_posDef_projectedGram_eq_zero (hn : 1 ≤ n) {ε₀ : ℝ}
    (hlicq : HasActiveLICQ g ε₀ d x) :
    (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ | ¬ (projectedGram g ε₀ x P).PosDef} = 0 := by
  have hqd : Fintype.card {i : Fin m // i ∈ activeSet g ε₀ x} ≤ d := by
    rw [Fintype.card_coe]; exact le_of_lt ((hasActiveLICQ_iff ..).mp hlicq).2
  have hsub : {P : Matrix (Fin d) (Fin n) ℝ | ¬ (projectedGram g ε₀ x P).PosDef} ⊆
      {P | ¬ ((P * activeGradMatrix g ε₀ x)ᵀ * (P * activeGradMatrix g ε₀ x)).PosDef} := by
    intro P hnot hPG; apply hnot; rw [projectedGram_eq_smul_gram]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact hPG.smul (by positivity)
  rw [Measure.real, measure_mono_null hsub
    (ProbabilityTheory.measure_not_posDef_transpose_mul_stdGaussianMatrix_eq_zero
      (activeGradMatrix_mulVec_injective_of_licq hlicq) hqd), ENNReal.toReal_zero]

/-- **Proposition 1 (`\label{Proposition:dec_obj}`, repaired subspace bound)**: quadratic objective
decrease for the first RSG-LC direction `dirLC1`. -/
theorem prop_dec_obj_lc1 (hn : 1 ≤ n) {L ε₀ ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlicq : HasActiveLICQ g ε₀ d x) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)) ≤
            f x - (α - L * α ^ 2 * (1 + ε) / (2 * (n : ℝ))) *
              ‖WithLp.toLp 2
                (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2} := by
  simpa only [sub_zero] using one_sub_add_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := {P | ¬ (projectedGram g ε₀ x P).PosDef}) (b := badRowSet d n ε)
    (fun P hP ↦ by
      by_contra hnot; obtain ⟨hG, hrow⟩ := not_or.mp (by simpa only [mem_union] using hnot)
      exact hP (dec_obj_lc1_of_good (by omega) hf (not_not.mp hG)
        (row_bound_of_not_mem_badRowSet (by omega) hrow _)))
    (le_of_eq (measureReal_not_posDef_projectedGram_eq_zero hn hlicq))
    (ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1)

/-- **Proposition 2 (uniform lower-bound form)**: parameterized by
any positive lower bound `lamStar` on `(activeGram_isHermitian g ε₀ x).minEigenvalue`. -/
theorem prop_dec_obj_lc2_of_minEigenvalue_ge (hd : 1 ≤ d) (hn : 1 ≤ n) {L ε₀ ε lamStar α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hlam_pos : 0 < lamStar)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hlicq : HasActiveLICQ g ε₀ d x) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)) ≤
            f x - ((d : ℝ) / (n : ℝ)) *
              (α - L * α ^ 2 * (1 + ε) / (2 * (1 - ε) * lamStar)) *
              ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2} := by
  refine one_sub_add_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := badRowSet d n ε) (b := badColSet d g ε₀ ε x) (fun P hP ↦ ?_)
    (ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1)
    (measureReal_badColSet_le hd hε0 hε1)
  by_contra hnot; obtain ⟨hrow, hcol⟩ := not_or.mp (by simpa only [mem_union] using hnot)
  obtain ⟨hG, hmin'⟩ := projectedGram_good_of_not_mem_badColSet (by omega) (by omega) hε1 hlicq
    hmin hcol
  exact hP (dec_obj_lc2_of_good (by omega) (by omega) hε1 hlam_pos hf hG hmin'
    (row_bound_of_not_mem_badRowSet (by omega) hrow _))

/-- **Proposition 2 (`\label{Proposition:obj_dec_2}`, repaired subspace bound)**: objective decrease
for `dirLC2` on a nonempty active set using `(activeGram_isHermitian g ε₀ x).minEigenvalue`. -/
theorem prop_dec_obj_lc2 (hd : 1 ≤ d) (hn : 1 ≤ n) {L ε₀ ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}]
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlicq : HasActiveLICQ g ε₀ d x) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)) ≤
            f x - ((d : ℝ) / (n : ℝ)) *
              (α - L * α ^ 2 * (1 + ε) /
                (2 * (1 - ε) * (activeGram_isHermitian g ε₀ x).minEigenvalue)) *
              ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2} :=
  prop_dec_obj_lc2_of_minEigenvalue_ge hd hn hε0 hε1
    (activeGram_posDef_of_licq hlicq).minEigenvalue_pos hf le_rfl hlicq

/-- **Proposition 3**: single-step
feasibility for affine constraints along `dirLC1` with the exact paper probability bound. -/
theorem prop_feasibility_lc1 (hd : 1 ≤ d) (hn : 1 ≤ n) {ε₀ ε Uf α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hUf_pos : 0 < Uf) (hUf : ‖gradient f x‖ ≤ Uf)
    (haff : ∀ i : Fin m, IsAffineConstraint (g i))
    (hfeas : x ∈ feasibleSet g) (hlicq : HasActiveLICQ g ε₀ d x)
    (hα0 : 0 ≤ α) (hα1 : α ≤ (ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ)))) :
    1 - 2 * ((m - (activeSet g ε₀ x).card + 1 : ℕ) : ℝ) *
        Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P) ∈ feasibleSet g} := by
  simpa only [sub_zero] using one_sub_add_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := {P | ¬ (projectedGram g ε₀ x P).PosDef}) (b := badGradSet d f g ε₀ ε x)
    (fun P hP ↦ by
      by_contra hnot; obtain ⟨hG, hgrad⟩ := not_or.mp (by simpa only [mem_union] using hnot)
      obtain ⟨hjl_f, hjl_g⟩ := jl_of_not_mem_badGradSet hgrad
      exact hP (feasibility_lc1_of_good (by omega) (by omega) hε0 hUf_pos hUf haff hfeas
        (not_not.mp hG) hjl_f hjl_g hα0 hα1))
    (le_of_eq (measureReal_not_posDef_projectedGram_eq_zero hn hlicq))
    (measureReal_badGradSet_le hε0 hε1)

/-- **Proposition 4 (`\label{proposition:Feasibility with linear inequality2}`, repaired subspace
bound)**: single-step feasibility for affine constraints along `dirLC2`. -/
theorem prop_feasibility_lc2 (hd : 1 ≤ d) (hn : 1 ≤ n) {ε₀ ε Uf lamStar α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hUf_pos : 0 < Uf) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (haff : ∀ i : Fin m, IsAffineConstraint (g i))
    (hfeas : x ∈ feasibleSet g) (hlicq : HasActiveLICQ g ε₀ d x)
    (hα0 : 0 ≤ α)
    (hα1 : α ≤ ((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀) :
    1 - 2 * ((m - (activeSet g ε₀ x).card + 1 : ℕ) : ℝ) *
          Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P) ∈ feasibleSet g} := by
  refine one_sub_add_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := badGradSet d f g ε₀ ε x) (b := badColSet d g ε₀ ε x) (fun P hP ↦ ?_)
    (measureReal_badGradSet_le hε0 hε1) (measureReal_badColSet_le hd hε0 hε1)
  by_contra hnot; obtain ⟨hgrad, hcol⟩ := not_or.mp (by simpa only [mem_union] using hnot)
  obtain ⟨hG, hmin'⟩ := projectedGram_good_of_not_mem_badColSet (by omega) (by omega) hε1 hlicq
    hmin hcol
  obtain ⟨hjl_f, hjl_g⟩ := jl_of_not_mem_badGradSet hgrad
  exact hP (feasibility_lc2_of_good (by omega) (by omega) hε0 hε1 hUf_pos hlam_pos hUf haff hfeas
    hG hmin' hjl_f hjl_g hα0 hα1)

end ProbabilisticPropositions

end Papers.arxiv_2307_03335
