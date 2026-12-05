module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2310_19807.MdpNpg

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Fisher Information Matrix Spectral Bounds and Exact NPG Direction

Spectral sandwich bounds for the Fisher information matrix `F(θ)` and its inverse `F(θ)⁻¹`,
the `L_J`-smoothness constant and quadratic Descent Lemma lower bound, and the exact NPG direction
norm bound.

## Main declarations

- **Fisher information matrix and inverse spectral sandwich**: `fisherMatrix`,
  `fisherMatrix_isHermitian`, `integrable_fisherMatrix_entry`,
  `integrable_fisherMatrix_entry_of_forall`, `integrable_inner_sq_fisherMatrix`,
  `inner_fisherMatrix_bilinear_eq`, `inner_fisherMatrix_eq`, `matVec_fisherMatrix_eq`,
  `fisherMatrix_posSemidef`, `inner_fisherMatrix_le`, `norm_fisherMatrix_matVec_le`,
  `posDef_of_quadratic_lower_bound`, `muF_le_sq_of_quadratic_bounds`, `muF_mul_dim_le_sq`,
  `norm_matVec_inv_le_of_quadratic_lower_bound`, `inner_matVec_inv_ge_of_quadratic_upper_bound`.
- **Smoothness constant, Descent Lemma, and exact NPG direction**: `smoothnessConst`,
  `smoothnessConst_nonneg`, `smoothnessConst_pos`, `descent_lower_bound`, `exactNpgDir`,
  `norm_exactNpgDir_le`, `norm_add_sq_le_young`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Section 4 and
Appendix A):

- `\label{assume:policy}`, `\label{fisher_bound}`: `fisherMatrix`,
  `fisherMatrix_isHermitian`, `integrable_fisherMatrix_entry`,
  `integrable_fisherMatrix_entry_of_forall`, `integrable_inner_sq_fisherMatrix`,
  `inner_fisherMatrix_bilinear_eq`, `inner_fisherMatrix_eq`, `matVec_fisherMatrix_eq`,
  `fisherMatrix_posSemidef`, `inner_fisherMatrix_le`, `norm_fisherMatrix_matVec_le`,
  `posDef_of_quadratic_lower_bound`, `muF_le_sq_of_quadratic_bounds`, `muF_mul_dim_le_sq`,
  `norm_matVec_inv_le_of_quadratic_lower_bound`, `inner_matVec_inv_ge_of_quadratic_upper_bound`.
- `\label{lemma:j_value}`: `smoothnessConst`, `smoothnessConst_nonneg`, `smoothnessConst_pos`,
  `descent_lower_bound` (see `PolicySmoothness.lean` for the proof that the MDP expected return
  satisfies `TauCeti.HasLipschitzGrad (smoothnessConst M G R γ)`).
- `\label{npg_bound}`: `exactNpgDir`, `norm_exactNpgDir_le`.

## Formalization Notes

In `\label{lemma:j_value}`, the right-hand side of the smoothness inequality is corrected from
`L_J ‖J(θ_i) - J(θ_j)‖` to `L_J ‖θ_i - θ_j‖`; see `Papers/arxiv_2310_19807/README.md`
(`## Formalization Notes`).
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Fisher information matrix and inverse spectral sandwich -/

section FisherMatrix

open MeasureTheory

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}

/-- Fisher information matrix
`F(θ) = ∫_{(s, a)} score(s, a) score(s, a)ᵀ dν` on `Fin d`. -/
noncomputable def fisherMatrix (ν : Measure (S × A))
    (score : S → A → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ p : S × A, WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j ∂ν

theorem fisherMatrix_def (ν : Measure (S × A))
    (score : S → A → EuclideanSpace ℝ (Fin d)) :
    fisherMatrix ν score =
      Matrix.of fun i j ↦
        ∫ p : S × A, WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j ∂ν := by rfl

/-- `fisherMatrix ν score` is Hermitian (symmetric over `ℝ`). -/
theorem fisherMatrix_isHermitian (ν : Measure (S × A))
    (score : S → A → EuclideanSpace ℝ (Fin d)) :
    (fisherMatrix ν score).IsHermitian := by
  ext i j
  simp [fisherMatrix_def, Matrix.conjTranspose_apply, mul_comm]

/-- Entrywise integrability of `score(s, a)_i * score(s, a)_j` under a finite measure `ν` when
`score` is jointly measurable and uniformly norm-bounded by `G`. -/
theorem integrable_fisherMatrix_entry (ν : Measure (S × A)) [IsFiniteMeasure ν]
    {G : ℝ} {score : S → A → EuclideanSpace ℝ (Fin d)}
    (hscore_meas : Measurable (fun p : S × A ↦ score p.1 p.2))
    (hscore : ∀ s a, ‖score s a‖ ≤ G) :
    ∀ i j : Fin d,
      Integrable (fun p : S × A ↦ WithLp.ofLp (score p.1 p.2) i *
        WithLp.ofLp (score p.1 p.2) j) ν := by
  intro i j
  have hcoord : ∀ k : Fin d, Measurable (fun p : S × A ↦ WithLp.ofLp (score p.1 p.2) k) :=
    fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp hscore_meas
  refine Integrable.of_bound ((hcoord i).mul (hcoord j)).aestronglyMeasurable (G ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hi : |WithLp.ofLp (score p.1 p.2) i| ≤ G :=
    (PiLp.norm_apply_le (score p.1 p.2) i).trans (hscore p.1 p.2)
  have hj : |WithLp.ofLp (score p.1 p.2) j| ≤ G :=
    (PiLp.norm_apply_le (score p.1 p.2) j).trans (hscore p.1 p.2)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

/-- Entrywise integrability of `score(s, a)_i * score(s, a)_j` on countable action spaces with
measurable singletons from state-measurability for each action `a`. -/
theorem integrable_fisherMatrix_entry_of_forall [Countable A] [MeasurableSingletonClass A]
    (ν : Measure (S × A)) [IsFiniteMeasure ν]
    {G : ℝ} {score : S → A → EuclideanSpace ℝ (Fin d)}
    (hscore_meas : ∀ a, Measurable (fun s ↦ score s a))
    (hscore : ∀ s a, ‖score s a‖ ≤ G) :
    ∀ i j : Fin d,
      Integrable (fun p : S × A ↦ WithLp.ofLp (score p.1 p.2) i *
        WithLp.ofLp (score p.1 p.2) j) ν :=
  integrable_fisherMatrix_entry ν (measurable_uncurry_of_forall hscore_meas) hscore

/-- Integrability of `p ↦ ⟪score(p.1, p.2), v⟫^2` from entrywise integrability of
`fisherMatrix`. -/
theorem integrable_inner_sq_fisherMatrix {ν : Measure (S × A)}
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : S × A ↦ ⟪score p.1 p.2, v⟫ ^ 2) ν := by
  have heq : (fun p : S × A ↦ ⟪score p.1 p.2, v⟫ ^ 2) =
      fun p : S × A ↦ ∑ i : Fin d, ∑ j : Fin d, (WithLp.ofLp v i * WithLp.ofLp v j) *
        (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) := by
    ext p
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (h_int i j).const_mul _

/-- Bilinear form of `fisherMatrix ν score` equals `∫ p, ⟪score p, u⟫ * ⟪score p, v⟫ ∂ν`. -/
theorem inner_fisherMatrix_bilinear_eq {ν : Measure (S × A)}
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, matVec (fisherMatrix ν score) v⟫ =
      ∫ p : S × A, ⟪score p.1 p.2, u⟫ * ⟪score p.1 p.2, v⟫ ∂ν := by
  rw [inner_matVec_right, fisherMatrix_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have h1 : ∑ i : Fin d, WithLp.ofLp u i *
        ∑ j : Fin d, (∫ p : S × A, WithLp.ofLp (score p.1 p.2) i *
          WithLp.ofLp (score p.1 p.2) j ∂ν) * WithLp.ofLp v j =
      ∑ i : Fin d, ∫ p : S × A, ∑ j : Fin d, (WithLp.ofLp u i * WithLp.ofLp v j) *
        (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ∂ν := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hrow : ∀ j : Fin d, WithLp.ofLp u i *
          ((∫ p : S × A, WithLp.ofLp (score p.1 p.2) i *
            WithLp.ofLp (score p.1 p.2) j ∂ν) * WithLp.ofLp v j) =
        ∫ p : S × A, (WithLp.ofLp u i * WithLp.ofLp v j) *
          (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ∂ν := by
      intro j
      calc WithLp.ofLp u i * ((∫ p : S × A, WithLp.ofLp (score p.1 p.2) i *
              WithLp.ofLp (score p.1 p.2) j ∂ν) * WithLp.ofLp v j)
          = (WithLp.ofLp u i * WithLp.ofLp v j) *
              ∫ p : S × A, WithLp.ofLp (score p.1 p.2) i *
                WithLp.ofLp (score p.1 p.2) j ∂ν := by ring
        _ = ∫ p : S × A, (WithLp.ofLp u i * WithLp.ofLp v j) *
              (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ∂ν :=
            (integral_const_mul _ _).symm
    simp_rw [hrow]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ (h_int i j).const_mul _]
  rw [h1, ← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (h_int i j).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of `fisherMatrix ν score` equals `∫ p, ⟪score p, v⟫^2 ∂ν`. -/
theorem inner_fisherMatrix_eq {ν : Measure (S × A)}
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, matVec (fisherMatrix ν score) v⟫ = ∫ p : S × A, ⟪score p.1 p.2, v⟫ ^ 2 ∂ν := by
  simpa only [sq] using inner_fisherMatrix_bilinear_eq h_int v v

/-- Vector evaluation `matVec (fisherMatrix ν score) v = ∫ p, ⟪score p, v⟫ • score p ∂ν`. -/
theorem matVec_fisherMatrix_eq {ν : Measure (S × A)}
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (v : EuclideanSpace ℝ (Fin d)) :
    matVec (fisherMatrix ν score) v =
      ∫ p : S × A, ⟪score p.1 p.2, v⟫ • score p.1 p.2 ∂ν := by
  have hcoord : ∀ i : Fin d,
      (fun p : S × A ↦ WithLp.ofLp (⟪score p.1 p.2, v⟫ • score p.1 p.2) i) =
      fun p : S × A ↦ ∑ j : Fin d, WithLp.ofLp v j *
        (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) := by
    intro i
    ext p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hi_int : ∀ i : Fin d,
      Integrable (fun p : S × A ↦ (⟪score p.1 p.2, v⟫ • score p.1 p.2) i) ν := by
    intro i
    rw [hcoord i]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (h_int i j).const_mul _
  ext i
  rw [ofLp_matVec, fisherMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow : ∑ j : Fin d, (∫ p : S × A, WithLp.ofLp (score p.1 p.2) i *
        WithLp.ofLp (score p.1 p.2) j ∂ν) * WithLp.ofLp v j =
      ∫ p : S × A, ∑ j : Fin d, WithLp.ofLp v j *
        (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ∂ν := by
    have hmul : ∀ j : Fin d, (∫ p : S × A, WithLp.ofLp (score p.1 p.2) i *
          WithLp.ofLp (score p.1 p.2) j ∂ν) * WithLp.ofLp v j =
        ∫ p : S × A, WithLp.ofLp v j *
          (WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ∂ν := by
      intro j
      rw [mul_comm, ← integral_const_mul]
    simp_rw [hmul]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ (h_int i j).const_mul _]
  rw [hrow, ← hcoord i]
  exact (eval_integral_piLp hi_int i).symm

/-- `fisherMatrix ν score` is positive semidefinite whenever its entries are `ν`-integrable. -/
theorem fisherMatrix_posSemidef {ν : Measure (S × A)}
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν) :
    (fisherMatrix ν score).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fisherMatrix_isHermitian ν score) fun x ↦ ?_
  have h := inner_fisherMatrix_eq h_int (WithLp.toLp 2 x)
  rw [inner_matVec_right] at h
  have hint : 0 ≤ ∫ p : S × A, ⟪score p.1 p.2, WithLp.toLp 2 x⟫ ^ 2 ∂ν :=
    integral_nonneg fun _ ↦ sq_nonneg _
  simpa [← h] using hint

/-- Upper quadratic bound `⟪v, F(θ) v⟫ ≤ G^2 * ‖v‖^2` when `‖score(s, a)‖ ≤ G` and `ν` is a
probability measure on `S × A`. -/
theorem inner_fisherMatrix_le {G : ℝ} {ν : Measure (S × A)} [IsProbabilityMeasure ν]
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (hscore : ∀ s a, ‖score s a‖ ≤ G) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, matVec (fisherMatrix ν score) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fisherMatrix_eq h_int]
  calc ∫ p : S × A, ⟪score p.1 p.2, v⟫ ^ 2 ∂ν
      ≤ ∫ _ : S × A, (G ^ 2 * ‖v‖ ^ 2) ∂ν := by
        refine integral_mono (integrable_inner_sq_fisherMatrix h_int v) (integrable_const _)
          fun p ↦ ?_
        have hcs : |⟪score p.1 p.2, v⟫| ≤ G * ‖v‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hscore p.1 p.2) (norm_nonneg v))
        calc ⟪score p.1 p.2, v⟫ ^ 2 = |⟪score p.1 p.2, v⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (G * ‖v‖) ^ 2 := by gcongr
          _ = G ^ 2 * ‖v‖ ^ 2 := by ring
    _ = G ^ 2 * ‖v‖ ^ 2 := by simp

/-- Operator-norm bound `‖F(θ) v‖ ≤ G^2 * ‖v‖` when `‖score(s, a)‖ ≤ G` and `ν` is a probability
measure on `S × A`. -/
theorem norm_fisherMatrix_matVec_le {G : ℝ} {ν : Measure (S × A)} [IsProbabilityMeasure ν]
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (hscore : ∀ s a, ‖score s a‖ ≤ G) (v : EuclideanSpace ℝ (Fin d)) :
    ‖matVec (fisherMatrix ν score) v‖ ≤ G ^ 2 * ‖v‖ :=
  norm_matVec_le_of_posSemidef_quadratic_upper_bound (fisherMatrix_posSemidef h_int)
    (sq_nonneg G) (inner_fisherMatrix_le h_int hscore) v

/-- Any Hermitian matrix `F` satisfying `⟪v, F v⟫ ≥ μ_F * ‖v‖^2` with `μ_F > 0` is positive
definite. -/
theorem posDef_of_quadratic_lower_bound {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsHermitian)
    {μF : ℝ} (hμF : 0 < μF)
    (hlow : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec F v⟫) :
    F.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hF fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun (congrArg WithLp.ofLp h0) i)
  have hpos : 0 < μF * ‖v‖ ^ 2 := mul_pos hμF (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  have hinner := hlow v
  rw [inner_matVec_right] at hinner
  simpa [v] using hpos.trans_le hinner

/-- When `1 ≤ d` and `μ_F * ‖v‖^2 ≤ ⟪v, F v⟫ ≤ G^2 * ‖v‖^2` for all `v`, we necessarily have
`μ_F ≤ G^2`. -/
theorem muF_le_sq_of_quadratic_bounds {F : Matrix (Fin d) (Fin d) ℝ} (hd : 1 ≤ d)
    {μF G : ℝ} (hlow : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec F v⟫)
    (hhigh : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, matVec F v⟫ ≤ G ^ 2 * ‖v‖ ^ 2) :
    μF ≤ G ^ 2 := by
  let idx0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h1 := hlow e0
  have h2 := hhigh e0
  rw [he0, one_pow, mul_one] at h1 h2
  exact h1.trans h2

/-- Trace-spectral bound `(d : ℝ) * μ_F ≤ G^2` when `μ_F * ‖v‖^2 ≤ ⟪v, F(θ) v⟫`,
`‖score(s, a)‖ ≤ G`, and `ν` is a probability measure on `S × A`. -/
theorem muF_mul_dim_le_sq {G μF : ℝ} {ν : Measure (S × A)} [IsProbabilityMeasure ν]
    {score : S → A → EuclideanSpace ℝ (Fin d)}
    (h_int : ∀ i j : Fin d, Integrable (fun p : S × A ↦
      WithLp.ofLp (score p.1 p.2) i * WithLp.ofLp (score p.1 p.2) j) ν)
    (hscore : ∀ s a, ‖score s a‖ ≤ G)
    (hlow : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix ν score) v⟫) :
    (d : ℝ) * μF ≤ G ^ 2 := by
  have hunit : ∀ j : Fin d, μF ≤ ⟪EuclideanSpace.single j (1 : ℝ),
      matVec (fisherMatrix ν score) (EuclideanSpace.single j (1 : ℝ))⟫ := by
    intro j
    have hj := hlow (EuclideanSpace.single j (1 : ℝ))
    have hnorm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    simpa [hnorm] using hj
  have hsum : (d : ℝ) * μF ≤ ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
      matVec (fisherMatrix ν score) (EuclideanSpace.single j (1 : ℝ))⟫ := by
    calc (d : ℝ) * μF = ∑ _j : Fin d, μF := by simp
      _ ≤ ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
            matVec (fisherMatrix ν score) (EuclideanSpace.single j (1 : ℝ))⟫ :=
          Finset.sum_le_sum fun j _ ↦ hunit j
  have htrace : ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
        matVec (fisherMatrix ν score) (EuclideanSpace.single j (1 : ℝ))⟫ =
      ∫ p : S × A, ‖score p.1 p.2‖ ^ 2 ∂ν := by
    simp_rw [inner_fisherMatrix_eq h_int]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_inner_sq_fisherMatrix h_int _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [EuclideanSpace.inner_single_right]
  have hint_norm : Integrable (fun p : S × A ↦ ‖score p.1 p.2‖ ^ 2) ν := by
    have heq : (fun p : S × A ↦ ‖score p.1 p.2‖ ^ 2) =
        fun p : S × A ↦ ∑ j : Fin d, ⟪score p.1 p.2, EuclideanSpace.single j (1 : ℝ)⟫ ^ 2 := by
      ext p
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [EuclideanSpace.inner_single_right]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_inner_sq_fisherMatrix h_int _
  calc (d : ℝ) * μF
      ≤ ∫ p : S × A, ‖score p.1 p.2‖ ^ 2 ∂ν := htrace ▸ hsum
    _ ≤ ∫ _ : S × A, (G ^ 2 : ℝ) ∂ν :=
        integral_mono hint_norm (integrable_const _) fun p ↦ by
          nlinarith [norm_nonneg (score p.1 p.2), hscore p.1 p.2]
    _ = G ^ 2 := by simp

/-- Inverse operator norm bound `‖F⁻¹ u‖ ≤ μ_F⁻¹ * ‖u‖` from `⟪v, F v⟫ ≥ μ_F * ‖v‖^2`
(`μ_F > 0`). -/
theorem norm_matVec_inv_le_of_quadratic_lower_bound {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsHermitian) {μF : ℝ} (hμF : 0 < μF)
    (hlow : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec F v⟫)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖matVec F⁻¹ u‖ ≤ μF⁻¹ * ‖u‖ := by
  have hpos : F.PosDef := posDef_of_quadratic_lower_bound hF hμF hlow
  set w := matVec F⁻¹ u
  have hw : matVec F w = u := matVec_mulVec_inv hpos u
  by_cases hw0 : w = 0
  · simp [hw0, mul_nonneg (inv_nonneg.mpr hμF.le) (norm_nonneg u)]
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h1 : μF * ‖w‖ ^ 2 ≤ ⟪w, u⟫ := by simpa [hw] using hlow w
    have h2 : ⟪w, u⟫ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
    have h3 : μF * ‖w‖ ≤ ‖u‖ := by nlinarith [sq_nonneg ‖w‖]
    calc ‖w‖ = μF⁻¹ * (μF * ‖w‖) := by field_simp [hμF.ne']
      _ ≤ μF⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hμF.le)

/-- Inverse quadratic lower bound `⟪u, F⁻¹ u⟫ ≥ (1 / G^2) * ‖u‖^2` from `0 < μ_F`, `0 < G`,
`μ_F * ‖v‖^2 ≤ ⟪v, F v⟫ ≤ G^2 * ‖v‖^2`. -/
theorem inner_matVec_inv_ge_of_quadratic_upper_bound {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsHermitian) {μF G : ℝ} (hμF : 0 < μF) (hG : 0 < G)
    (hlow : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec F v⟫)
    (hhigh : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, matVec F v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)
    (u : EuclideanSpace ℝ (Fin d)) :
    (1 / G ^ 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, matVec F⁻¹ u⟫ := by
  have hpos : F.PosDef := posDef_of_quadratic_lower_bound hF hμF hlow
  by_cases hu0 : u = 0
  · simp [hu0]
  · set w := matVec F⁻¹ u
    have hw : matVec F w = u := matVec_mulVec_inv hpos u
    have hu_quad_pos : 0 < ⟪u, matVec F u⟫ := inner_matVec_pos hpos hu0
    have hu_quad_le : ⟪u, matVec F u⟫ ≤ G ^ 2 * ‖u‖ ^ 2 := hhigh u
    let t : ℝ := ‖u‖ ^ 2 / ⟪u, matVec F u⟫
    have hnonneg : 0 ≤ ⟪t • u - w, matVec F (t • u - w)⟫ :=
      inner_matVec_nonneg hpos.posSemidef (t • u - w)
    have hexp : ⟪t • u - w, matVec F (t • u - w)⟫ =
        t ^ 2 * ⟪u, matVec F u⟫ - 2 * t * ‖u‖ ^ 2 + ⟪u, w⟫ := by
      rw [matVec_sub, matVec_smul, hw, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← inner_matVec_comm hF w u, hw,
        real_inner_self_eq_norm_sq, real_inner_comm w u]
      ring
    have ht_eval : t ^ 2 * ⟪u, matVec F u⟫ - 2 * t * ‖u‖ ^ 2 = -(‖u‖ ^ 4 / ⟪u, matVec F u⟫) := by
      dsimp only [t]
      field_simp [hu_quad_pos.ne']
      ring
    have hinv_ge : ‖u‖ ^ 4 / ⟪u, matVec F u⟫ ≤ ⟪u, w⟫ := by linarith
    have hG2 : 0 < G ^ 2 := sq_pos_of_pos hG
    have hdiv : (1 / G ^ 2 : ℝ) * ‖u‖ ^ 2 ≤ ‖u‖ ^ 4 / ⟪u, matVec F u⟫ := by
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hG2 hu_quad_pos]
      have hunorm : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
      calc ‖u‖ ^ 2 * ⟪u, matVec F u⟫ ≤ ‖u‖ ^ 2 * (G ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_quad_le hunorm
        _ = ‖u‖ ^ 4 * G ^ 2 := by ring
    exact hdiv.trans hinv_ge

end FisherMatrix

/-! ### Smoothness constant, Descent Lemma, exact NPG direction, and Young's inequality -/

section SmoothnessAndNpgDir

variable {d : ℕ}

/-- Smoothness modulus `L_J = M * R / (1 - γ)^2 + 2 * G^2 * R / (1 - γ)^3` of the expected
return `J`. -/
noncomputable def smoothnessConst (M G R γ : ℝ) : ℝ :=
  M * R / (1 - γ) ^ 2 + 2 * G ^ 2 * R / (1 - γ) ^ 3

theorem smoothnessConst_def (M G R γ : ℝ) :
    smoothnessConst M G R γ = M * R / (1 - γ) ^ 2 + 2 * G ^ 2 * R / (1 - γ) ^ 3 := by rfl

/-- Nonnegativity of `smoothnessConst M G R γ` when `0 ≤ M`, `0 ≤ R`, and `γ < 1`. -/
theorem smoothnessConst_nonneg {M G R γ : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hγ1 : γ < 1) :
    0 ≤ smoothnessConst M G R γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [smoothnessConst_def]
  positivity

/-- Positivity of `smoothnessConst M G R γ` when `M > 0`, `G > 0`, `R > 0`, and `γ < 1`. -/
theorem smoothnessConst_pos {M G R γ : ℝ} (hM : 0 < M) (hG : 0 < G) (hR : 0 < R) (hγ1 : γ < 1) :
    0 < smoothnessConst M G R γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [smoothnessConst_def]
  positivity

/-- Quadratic lower ascent bound (Descent Lemma) for any `L_J`-smooth objective
`TauCeti.HasLipschitzGrad L_J J gradJ`:
`J θ' ≥ J θ + ⟪gradJ θ, θ' - θ⟫ - (L_J / 2) * ‖θ' - θ‖^2`. -/
theorem descent_lower_bound {LJ : ℝ} {J : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradJ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : TauCeti.HasLipschitzGrad LJ J gradJ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    J θ + ⟪gradJ θ, θ' - θ⟫ - (LJ / 2 : ℝ) * ‖θ' - θ‖ ^ 2 ≤ J θ' := by
  have h := (abs_le.mp (hL.abs_sub_sub_inner_le θ θ')).1
  linarith

/-- Exact natural policy gradient direction `w_⋆ = F⁻¹ grad`. -/
noncomputable def exactNpgDir (F : Matrix (Fin d) (Fin d) ℝ)
    (grad : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVec F⁻¹ grad

@[simp]
theorem exactNpgDir_def (F : Matrix (Fin d) (Fin d) ℝ)
    (grad : EuclideanSpace ℝ (Fin d)) :
    exactNpgDir F grad = matVec F⁻¹ grad := by rfl

/-- Norm bound `‖w_⋆‖ ≤ G * R / (μ_F * (1 - γ)^2)` on the exact NPG direction. -/
theorem norm_exactNpgDir_le {F : Matrix (Fin d) (Fin d) ℝ} {grad : EuclideanSpace ℝ (Fin d)}
    {μF G R γ : ℝ} (hμF : 0 < μF)
    (hinv : ‖matVec F⁻¹ grad‖ ≤ μF⁻¹ * ‖grad‖)
    (hgrad : ‖grad‖ ≤ G * R / (1 - γ) ^ 2) :
    ‖exactNpgDir F grad‖ ≤ G * R / (μF * (1 - γ) ^ 2) := by
  rw [exactNpgDir_def]
  calc ‖matVec F⁻¹ grad‖ ≤ μF⁻¹ * ‖grad‖ := hinv
    _ ≤ μF⁻¹ * (G * R / (1 - γ) ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad (inv_nonneg.mpr hμF.le)
    _ = G * R / (μF * (1 - γ) ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring

/-- Young's norm-squared inequality `‖u + v‖^2 ≤ (1 + c) * ‖u‖^2 + (1 + c⁻¹) * ‖v‖^2` for any
`c > 0` in a real inner product space. -/
theorem norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {c : ℝ} (hc : 0 < c) :
    ‖u + v‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + c⁻¹) * ‖v‖ ^ 2 := by
  let s : ℝ := Real.sqrt c
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, sq, zero_mul] at hs_sq; linarith
  have hnonneg : 0 ≤ ‖s • u - s⁻¹ • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg c), abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)),
    inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hnonneg
  have hcross : s * (s⁻¹ * ⟪u, v⟫) = ⟪u, v⟫ := by
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  have hinv_sq : (s⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, hs_sq]
  rw [mul_pow, mul_pow, hs_sq, hinv_sq, hcross] at hnonneg
  rw [norm_add_sq_real]
  linarith

end SmoothnessAndNpgDir

end Papers.arxiv_2310_19807
