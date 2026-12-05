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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2307_03335.Defs

/-!
# Sketching Operators, Gram Matrices, and Search Directions for RSG-LC and RSG-NC

Matrix operators, projected Gram matrices, Lagrange multiplier estimates, orthogonal and oblique
projections, and search directions for the randomized subspace gradient algorithms RSG-LC
(Section 3) and RSG-NC (Section 4) of Nozawa, Poirion, and Takeda (`arXiv:2307.03335`).

## Main declarations

* `Papers.arxiv_2307_03335.sketchMatrix`, `activeGradMatrix`, `activeGram`, `projectedGram`,
  `activeGram_posDef_of_licq`, `projectedGram_isHermitian`, `projectedGram_eq_smul_gram`.
* `Papers.arxiv_2307_03335.lagrangeMultiplier`, `projZ`, `dirLC1`, `dirLC2`.
* `Papers.arxiv_2307_03335.projGradNormVec`, `muParam`, `nuVec`, `perturbedGradMatrix`,
  `obliqueGram`, `barLambda`, `projR'`, `projR`, `dirNC1`, `barDir`, `yParam`, `dirNC2`.

## Source correspondence

Read against `main.tex` (`arXiv:2307.03335`):
* Section 3, Eqs.,,,: `sketchMatrix`, `activeGradMatrix`, `activeGram`, `projectedGram`,
  `lagrangeMultiplier`, `projZ`, `dirLC1`, `dirLC2`.
* Section 4, Eqs.,,,,,,:
  `projGradNormVec`, `muParam`, `nuVec`, `perturbedGradMatrix`, `obliqueGram`, `barLambda`,
  `projR'`, `projR`, `dirNC1`, `barDir`, `yParam`, `dirNC2`.
-/

public section

noncomputable section

open Real
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2307_03335

section AlgorithmOperators

variable {d n m : ℕ}

/-- Scaled random sketching matrix `M_k = (1 / n) P_kᵀ : Matrix (Fin n) (Fin d) ℝ`. -/
def sketchMatrix (P : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  (1 / (n : ℝ)) • Pᵀ

/-- Definitional unfolding of `sketchMatrix`. -/
theorem sketchMatrix_def (P : Matrix (Fin d) (Fin n) ℝ) :
    sketchMatrix P = (1 / (n : ℝ)) • Pᵀ := by rfl

/-- Action of `(sketchMatrix P)ᵀ` on a vector `v : Fin n → ℝ`: equals `(1 / n) • (P *ᵥ v)`. -/
theorem sketchMatrix_transpose_mulVec (P : Matrix (Fin d) (Fin n) ℝ) (v : Fin n → ℝ) :
    (sketchMatrix P)ᵀ *ᵥ v = (1 / (n : ℝ)) • (P *ᵥ v) := by
  rw [sketchMatrix_def, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mulVec]

/-- Action of `sketchMatrix P` on a vector `u : Fin d → ℝ`: equals `(1 / n) • (Pᵀ *ᵥ u)`. -/
theorem sketchMatrix_mulVec (P : Matrix (Fin d) (Fin n) ℝ) (u : Fin d → ℝ) :
    sketchMatrix P *ᵥ u = (1 / (n : ℝ)) • (Pᵀ *ᵥ u) := by
  rw [sketchMatrix_def, Matrix.smul_mulVec]

/-- Matrix `G_k = (∇ g_i(x))_{i ∈ A(x)}` whose columns are the active constraint gradients. -/
def activeGradMatrix (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) {i : Fin m // i ∈ activeSet g ε₀ x} ℝ :=
  Matrix.of fun r c ↦ gradient (g c.1) x r

/-- Definitional unfolding of `activeGradMatrix`. -/
theorem activeGradMatrix_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeGradMatrix g ε₀ x = Matrix.of fun r c ↦ gradient (g c.1) x r := by rfl

@[simp]
theorem activeGradMatrix_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : Fin n) (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    activeGradMatrix g ε₀ x r c = gradient (g c.1) x r := by rfl

/-- Column-combination formula `WithLp.toLp 2 (G_k *ᵥ v) = ∑ c, v c • ∇ g_c(x)`. -/
theorem activeGradMatrix_mulVec_eq_sum (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) :
    WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ v) =
      ∑ c : {i : Fin m // i ∈ activeSet g ε₀ x}, v c • gradient (g c.1) x := by
  ext r
  simp only [Matrix.mulVec, dotProduct, activeGradMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- Lifting `activeGradMatrix *ᵥ lam` equals `∑ i : Fin m, liftMultiplier ... lam i • ∇ g_i(x)`. -/
theorem activeGradMatrix_mulVec_eq_sum_liftMultiplier (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) :
    WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ lam) =
      ∑ i : Fin m, liftMultiplier g ε₀ x lam i • gradient (g i) x := by
  classical
  rw [activeGradMatrix_mulVec_eq_sum]
  calc ∑ c : {i : Fin m // i ∈ activeSet g ε₀ x}, lam c • gradient (g c.1) x
      = ∑ c : {i : Fin m // i ∈ activeSet g ε₀ x},
          liftMultiplier g ε₀ x lam c.1 • gradient (g c.1) x :=
        Finset.sum_congr rfl fun c _ ↦ by rw [liftMultiplier_of_mem _ _ _ _ c.2]
    _ = ∑ i ∈ activeSet g ε₀ x, liftMultiplier g ε₀ x lam i • gradient (g i) x :=
        Finset.sum_coe_sort (activeSet g ε₀ x)
          (fun i ↦ liftMultiplier g ε₀ x lam i • gradient (g i) x)
    _ = ∑ i : Fin m, liftMultiplier g ε₀ x lam i • gradient (g i) x := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [liftMultiplier_of_not_mem _ _ _ _ hi, zero_smul]

/-- Coordinate formula `(G_kᵀ *ᵥ u) c = ⟪∇ g_c(x), u⟫_ℝ`. -/
theorem activeGradMatrix_transpose_mulVec_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    ((activeGradMatrix g ε₀ x)ᵀ *ᵥ u.ofLp) c = ⟪gradient (g c.1) x, u⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, activeGradMatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Active Gram matrix `G_kᵀ * G_k`. -/
def activeGram (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix {i : Fin m // i ∈ activeSet g ε₀ x} {i : Fin m // i ∈ activeSet g ε₀ x} ℝ :=
  (activeGradMatrix g ε₀ x)ᵀ * activeGradMatrix g ε₀ x

/-- Definitional unfolding of `activeGram`. -/
theorem activeGram_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeGram g ε₀ x = (activeGradMatrix g ε₀ x)ᵀ * activeGradMatrix g ε₀ x := by rfl

/-- `activeGram g ε₀ x` is Hermitian (symmetric). -/
theorem activeGram_isHermitian (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (activeGram g ε₀ x).IsHermitian := by
  rw [activeGram_def, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Under `HasActiveLICQ`, `activeGradMatrix g ε₀ x` has injective column action. -/
theorem activeGradMatrix_mulVec_injective_of_licq {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hlicq : HasActiveLICQ g ε₀ d x) :
    Function.Injective (activeGradMatrix g ε₀ x).mulVec := by
  intro u v huv
  have hdiff : WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ (u - v)) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]; rfl
  rw [activeGradMatrix_mulVec_eq_sum] at hdiff
  have hzero := (Fintype.linearIndependent_iff.mp ((hasActiveLICQ_iff ..).mp hlicq).1) (u - v) hdiff
  exact funext fun c ↦ sub_eq_zero.mp (hzero c)

/-- Under `HasActiveLICQ`, `activeGram g ε₀ x` is positive definite. -/
theorem activeGram_posDef_of_licq {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : HasActiveLICQ g ε₀ d x) :
    (activeGram g ε₀ x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨activeGram_isHermitian g ε₀ x, fun v hv ↦ ?_⟩
  have hGv : activeGradMatrix g ε₀ x *ᵥ v ≠ 0 := fun h0 ↦
    hv (activeGradMatrix_mulVec_injective_of_licq hlicq (by rw [h0, Matrix.mulVec_zero]))
  have hdot : star v ⬝ᵥ (activeGram g ε₀ x *ᵥ v) =
      ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ v)‖ ^ 2 := by
    rw [activeGram_def, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  rw [hdot]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hGv (congrArg WithLp.ofLp h0))

/-- Projected Gram matrix `G_kᵀ * M_k * M_kᵀ * G_k`. -/
def projectedGram (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix {i : Fin m // i ∈ activeSet g ε₀ x} {i : Fin m // i ∈ activeSet g ε₀ x} ℝ :=
  (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x

/-- Definitional unfolding of `projectedGram`. -/
theorem projectedGram_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projectedGram g ε₀ x P =
      (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x :=
  by rfl

/-- `projectedGram g ε₀ x P` equals `((M_kᵀ * G_k)ᵀ) * (M_kᵀ * G_k)`. -/
theorem projectedGram_eq_transpose_mul (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projectedGram g ε₀ x P =
      ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x)ᵀ *
        ((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) := by
  rw [projectedGram_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- `projectedGram g ε₀ x P` is Hermitian (symmetric). -/
theorem projectedGram_isHermitian (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    (projectedGram g ε₀ x P).IsHermitian := by
  rw [projectedGram_eq_transpose_mul, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact scaling `projectedGram g ε₀ x P = (1 / n^2) • ((P * G_k)ᵀ * (P * G_k))`. -/
theorem projectedGram_eq_smul_gram (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projectedGram g ε₀ x P =
      (1 / ((n : ℝ) ^ 2)) • ((P * activeGradMatrix g ε₀ x)ᵀ * (P * activeGradMatrix g ε₀ x)) := by
  rw [projectedGram_eq_transpose_mul, sketchMatrix_def, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1; ring

/-- Lagrange multiplier estimate `λ^(k) = -(G_kᵀ M_k M_kᵀ G_k)⁻¹ G_kᵀ M_k M_kᵀ ∇ f(x)`
(Eq. `\label{def_lambda}`). -/
def lagrangeMultiplier (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ :=
  -((projectedGram g ε₀ x P)⁻¹ *ᵥ
    (((activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ (gradient f x).ofLp))

/-- Definitional unfolding of `lagrangeMultiplier`. -/
theorem lagrangeMultiplier_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    lagrangeMultiplier f g ε₀ x P =
      -((projectedGram g ε₀ x P)⁻¹ *ᵥ
        (((activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ
          (gradient f x).ofLp)) := by rfl

/-- Orthogonal projection matrix `Z_k = I - M_kᵀ G_k (G_kᵀ M_k M_kᵀ G_k)⁻¹ G_kᵀ M_k`
(Eq. `\label{def:Z_k}`). -/
def projZ (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹ *
    (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P

/-- Definitional unfolding of `projZ`. -/
theorem projZ_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projZ g ε₀ x P =
      1 - (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹ *
        (activeGradMatrix g ε₀ x)ᵀ * sketchMatrix P := by rfl

/-- First search direction of RSG-LC: `d_k = -M_kᵀ (∇ f(x) + G_k λ^(k))`
(Eq. `\label{def_dk_1}`). -/
def dirLC1 (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Fin d → ℝ :=
  -((sketchMatrix P)ᵀ *ᵥ
    ((gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ lagrangeMultiplier f g ε₀ x P))

/-- Definitional unfolding of `dirLC1`. -/
theorem dirLC1_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    dirLC1 f g ε₀ x P =
      -((sketchMatrix P)ᵀ *ᵥ
        ((gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ lagrangeMultiplier f g ε₀ x P)) := by rfl

/-- Second search direction of RSG-LC:
`d_k = -(d / n) M_kᵀ G_k (G_kᵀ M_k M_kᵀ G_k)⁻¹ [-λ^(k)]_+` (Eq. `\label{def_dk_2}`). -/
def dirLC2 (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Fin d → ℝ :=
  -(((d : ℝ) / (n : ℝ)) •
    (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹) *ᵥ
      posPartVec (-lagrangeMultiplier f g ε₀ x P)))

/-- Definitional unfolding of `dirLC2`. -/
theorem dirLC2_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    dirLC2 f g ε₀ x P =
      -(((d : ℝ) / (n : ℝ)) •
        (((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (projectedGram g ε₀ x P)⁻¹) *ᵥ
          posPartVec (-lagrangeMultiplier f g ε₀ x P))) := by rfl

/-- Projected active-gradient norm vector `s_k = (‖M_kᵀ ∇ g_i(x)‖)_{i ∈ A(x)}` (Section 4). -/
def projGradNormVec (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ :=
  fun c ↦ ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient (g c.1) x).ofLp)‖

/-- Definitional unfolding of `projGradNormVec`. -/
theorem projGradNormVec_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projGradNormVec g ε₀ x P =
      fun c ↦ ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient (g c.1) x).ofLp)‖ := by rfl

@[simp]
theorem projGradNormVec_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ)
    (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    projGradNormVec g ε₀ x P c =
      ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient (g c.1) x).ofLp)‖ := by rfl

/-- Choice of `μ_k = 1 / (2 √(s_kᵀ (G_kᵀ M_k M_kᵀ G_k)⁻¹ s_k))` in Lemma 3 and Algorithm 2. -/
def muParam (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  1 / (2 * Real.sqrt
    (projGradNormVec g ε₀ x P ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P)))

/-- Definitional unfolding of `muParam`. -/
theorem muParam_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    muParam g ε₀ x P =
      1 / (2 * Real.sqrt
        (projGradNormVec g ε₀ x P ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P))) :=
  by rfl

/-- Auxiliary vector `ν_k = (μ_k / ‖M_kᵀ ∇ f(x)‖) s_k` used in RSG-NC. -/
def nuVec (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ :=
  (muParam g ε₀ x P / ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖) •
    projGradNormVec g ε₀ x P

/-- Definitional unfolding of `nuVec`. -/
theorem nuVec_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    nuVec f g ε₀ x P =
      (muParam g ε₀ x P / ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖) •
        projGradNormVec g ε₀ x P := by rfl

/-- Rank-one perturbed active gradient matrix `G_k - ∇ f(x) ν_kᵀ` in RSG-NC. -/
def perturbedGradMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n) {i : Fin m // i ∈ activeSet g ε₀ x} ℝ :=
  activeGradMatrix g ε₀ x - Matrix.of fun r c ↦ gradient f x r * nuVec f g ε₀ x P c

/-- Definitional unfolding of `perturbedGradMatrix`. -/
theorem perturbedGradMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    perturbedGradMatrix f g ε₀ x P =
      activeGradMatrix g ε₀ x - Matrix.of fun r c ↦ gradient f x r * nuVec f g ε₀ x P c := by rfl

/-- Oblique Gram matrix `(G_k - ∇ f(x) ν_kᵀ)ᵀ M_k M_kᵀ G_k` in RSG-NC. -/
def obliqueGram (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix {i : Fin m // i ∈ activeSet g ε₀ x} {i : Fin m // i ∈ activeSet g ε₀ x} ℝ :=
  (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x

/-- Definitional unfolding of `obliqueGram`. -/
theorem obliqueGram_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    obliqueGram f g ε₀ x P =
      (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ *
        activeGradMatrix g ε₀ x := by rfl

/-- Perturbed Lagrange multiplier `\bar{λ}^{(k)}` of RSG-NC (Eq. `\label{eq:lambda in RSG-NC}`). -/
def barLambda (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ :=
  -((obliqueGram f g ε₀ x P)⁻¹ *ᵥ
    (((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ
      (gradient f x).ofLp))

/-- Definitional unfolding of `barLambda`. -/
theorem barLambda_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    barLambda f g ε₀ x P =
      -((obliqueGram f g ε₀ x P)⁻¹ *ᵥ
        (((perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ
          (gradient f x).ofLp)) := by rfl

/-- Oblique projection complement `R'_k` (Eq. `\label{defR'}`). -/
def projR' (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (obliqueGram f g ε₀ x P)⁻¹ *
    (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P

/-- Definitional unfolding of `projR'`. -/
theorem projR'_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projR' f g ε₀ x P =
      (sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x * (obliqueGram f g ε₀ x P)⁻¹ *
        (perturbedGradMatrix f g ε₀ x P)ᵀ * sketchMatrix P := by rfl

/-- Oblique projection matrix `R_k = I - R'_k` in RSG-NC. -/
def projR (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - projR' f g ε₀ x P

/-- Definitional unfolding of `projR`. -/
theorem projR_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    projR f g ε₀ x P = 1 - projR' f g ε₀ x P := by rfl

/-- First search direction of RSG-NC: `d_k = -M_kᵀ (∇ f(x) + G_k \bar{λ}^{(k)})`
(Eq. `\label{eq:direction1 in RSG-NC}`). -/
def dirNC1 (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Fin d → ℝ :=
  -((sketchMatrix P)ᵀ *ᵥ
    ((gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ barLambda f g ε₀ x P))

/-- Definitional unfolding of `dirNC1`. -/
theorem dirNC1_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    dirNC1 f g ε₀ x P =
      -((sketchMatrix P)ᵀ *ᵥ
        ((gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ barLambda f g ε₀ x P)) := by rfl

/-- Auxiliary direction `\bar{d}^{(k)}` of RSG-NC (Eqs. `\label{eq:d-bar1 in direction2 of RSG-NC}`
and `\label{eq:d-bar2 in direction2 of RSG-NC}`). -/
def barDir {κ : Type*} [Fintype κ] (ε₂ : ℝ) (lam : κ → ℝ) : κ → ℝ :=
  if ε₂ / 2 ≤ -(∑ j : κ, lam j) then
    fun _ ↦ 1
  else
    fun i ↦ stepNonpos (lam i) +
      ((∑ j : κ, if lam j ≤ 0 then -lam j else 0) /
        (2 * ∑ j : κ, if 0 < lam j then lam j else 0)) * stepPos (lam i)

/-- Definitional unfolding of `barDir`. -/
theorem barDir_def {κ : Type*} [Fintype κ] (ε₂ : ℝ) (lam : κ → ℝ) :
    barDir ε₂ lam =
      if ε₂ / 2 ≤ -(∑ j : κ, lam j) then
        fun _ ↦ 1
      else
        fun i ↦ stepNonpos (lam i) +
          ((∑ j : κ, if lam j ≤ 0 then -lam j else 0) /
            (2 * ∑ j : κ, if 0 < lam j then lam j else 0)) * stepPos (lam i) := by rfl

/-- Vector `y_k = (ε₂ d / n) (G_kᵀ M_k M_kᵀ G_k)⁻¹ \bar{d}^{(k)}` (Eq. `\label{def:yk}`). -/
def yParam (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ :=
  (ε₂ * (d : ℝ) / (n : ℝ)) •
    ((projectedGram g ε₀ x P)⁻¹ *ᵥ barDir ε₂ (lagrangeMultiplier f g ε₀ x P))

/-- Definitional unfolding of `yParam`. -/
theorem yParam_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    yParam f g ε₀ ε₂ x P =
      (ε₂ * (d : ℝ) / (n : ℝ)) •
        ((projectedGram g ε₀ x P)⁻¹ *ᵥ barDir ε₂ (lagrangeMultiplier f g ε₀ x P)) := by rfl

/-- Second search direction of RSG-NC:
`d_k = -(ε₂ d / n) M_kᵀ G_k (G_kᵀ M_k M_kᵀ G_k)⁻¹ \bar{d}^{(k)} = -M_kᵀ G_k y_k`
(Eq. `\label{eq:direction2 in RSG-NC}`). -/
def dirNC2 (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Fin d → ℝ :=
  -(((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ yParam f g ε₀ ε₂ x P)

/-- Definitional unfolding of `dirNC2`. -/
theorem dirNC2_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    dirNC2 f g ε₀ ε₂ x P =
      -(((sketchMatrix P)ᵀ * activeGradMatrix g ε₀ x) *ᵥ yParam f g ε₀ ε₂ x P) := by rfl

end AlgorithmOperators

end Papers.arxiv_2307_03335
