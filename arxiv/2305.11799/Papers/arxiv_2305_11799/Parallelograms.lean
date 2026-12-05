module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11799.ParallelogramEquality

/-!
# Sharp Low-Eigenvalue Bounds for Parallelograms (Theorem 3.1 and Remark 3.2)

Formalizes Theorem 3.1 and Remark 3.2 of Section 3
(*Bounds for low eigenvalues of parallelograms*) of Corentin Léna and Jonathan Rohleder,
*"Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant width"*
(`arXiv:2305.11799v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.remark_equality_lambda_eq`: Remark 3.2 characterizing
  `λ₊(P) = λ₋(P)` by `P.IsSquare`.
* `Papers.arxiv_2305_11799.theorem_parallel_bounds`: Theorem 3.1 (`\eqref{eq:mu2}`,
  `\eqref{eq:mu3}`, `\eqref{eq:mean}`) bounding `μ₂(P)`, `μ₃(P)`, and `(μ₂(P) + μ₃(P)) / 2`.
* `Papers.arxiv_2305_11799.theorem_parallel_eq_mu2_iff`, `theorem_parallel_eq_mu3_iff`,
  `theorem_parallel_eq_mean_iff`: equality characterizations in Theorem 3.1.

## Source correspondence

Corresponds to Theorem 3.1 (`\label{thm:parallel}`, `main.tex:443-468`) and Remark 3.2
(`\label{remEquality}`, `main.tex:470-471`) of `main.tex`
(`arXiv:2305.11799v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Remark 3.2: Equality `λ₊ = λ₋` Characterizes Squares -/

section Remark3_2

/-- **Remark 3.2**: `λ₊(P) = λ₋(P)` holds if and only if `P` is a square, in which case
`μ₂(P) = λ₋(P) = μ₃(P) = λ₊(P) = π² / ℓ₁²`. -/
theorem remark_equality_lambda_eq (P : Parallelogram) :
    (lambdaPlus P = lambdaMinus P ↔ P.IsSquare) ∧
      (P.IsSquare →
        mu2 P.toOpens = lambdaMinus P ∧
        lambdaMinus P = mu3 P.toOpens ∧
        mu3 P.toOpens = lambdaPlus P ∧
        lambdaPlus P = Real.pi ^ 2 / P.side1 ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [Parallelogram.isSquare_iff]
    constructor
    · intro heq; rw [lambdaPlus_apply, lambdaMinus_apply] at heq
      have hcoef : Real.pi ^ 2 / (2 * P.area ^ 2) ≠ 0 :=
        ne_of_gt (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos zero_lt_two
          (sq_pos_of_pos P.area_pos)))
      have hsqrt0 : Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
          (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) = 0 := by
        have hdiff := mul_left_cancel₀ hcoef heq; linarith
      have hrad0 : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
          (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 = 0 := by
        have h := congrArg (fun x ↦ x ^ 2) hsqrt0
        rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at h; exact h
      have hterm1 : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 = 0 := by
        have ha : 0 ≤ (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 := sq_nonneg _
        have hb : 0 ≤ (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by
          positivity
        linarith
      have hterm2 : (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 = 0 := by
        linarith
      refine ⟨?_, ?_⟩
      · rw [P.isRectangle_iff_cos_angle_eq_zero]
        have hpos : 0 < (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 := by
          have := P.side1_pos; have := P.side2_pos; have := Real.pi_pos; positivity
        rcases mul_eq_zero.mp hterm2 with h0 | h0
        · linarith
        · exact sq_eq_zero_iff.mp h0
      · rw [Parallelogram.isRhombus_iff]
        nlinarith [sq_eq_zero_iff.mp hterm1, P.side1_pos, P.side2_pos]
    · rintro ⟨hrect, hrhomb⟩
      rw [(rect_bounds_eq hrect).1, (rect_bounds_eq hrect).2.1,
        (Parallelogram.isRhombus_iff P).mp hrhomb, min_self, max_self]
  · intro hsq
    have hsq' := (Parallelogram.isSquare_iff P).mp hsq
    obtain ⟨hlm, hlp, _⟩ := rect_bounds_eq hsq'.1
    have hmu2 := P.mu2_toOpens_of_isSquare hsq
    have hmu3 := P.mu3_toOpens_of_isSquare hsq
    rw [(Parallelogram.isRhombus_iff P).mp hsq'.2, max_self] at hlm
    rw [(Parallelogram.isRhombus_iff P).mp hsq'.2, min_self] at hlp
    rw [(Parallelogram.isRhombus_iff P).mp hsq'.2] at hmu2 hmu3 ⊢
    exact ⟨by rw [hmu2, hlm], by rw [hlm, hmu3], by rw [hmu3, hlp], hlp⟩

end Remark3_2

/-! ### Theorem 3.1: Sharp Eigenvalue Bounds and Equality Characterizations -/

section Theorem3_1

private lemma area_div_pi_sq_mul_lambdaMinus (P : Parallelogram) :
    (P.side2 ^ 2 + P.side1 ^ 2 -
        Real.sqrt ((P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
          4 * (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) ^ 2)) / 2 =
      (P.area ^ 2 / Real.pi ^ 2) * lambdaMinus P := by
  have hdisc : (P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
      4 * (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) ^ 2 =
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by ring
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hA : P.area ^ 2 ≠ 0 := pow_ne_zero 2 P.area_pos.ne'
  rw [hdisc, lambdaMinus_apply]
  calc _ = ((P.area ^ 2 / Real.pi ^ 2) * (Real.pi ^ 2 / P.area ^ 2)) *
        ((P.side2 ^ 2 + P.side1 ^ 2 -
          Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
            (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) / 2) := by
        rw [div_mul_div_cancel₀ hpi, div_self hA, one_mul]
    _ = _ := by ring

private lemma area_div_pi_sq_mul_lambdaPlus (P : Parallelogram) :
    (P.side2 ^ 2 + P.side1 ^ 2 +
        Real.sqrt ((P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
          4 * (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) ^ 2)) / 2 =
      (P.area ^ 2 / Real.pi ^ 2) * lambdaPlus P := by
  have hdisc : (P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
      4 * (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) ^ 2 =
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by ring
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hA : P.area ^ 2 ≠ 0 := pow_ne_zero 2 P.area_pos.ne'
  rw [hdisc, lambdaPlus_apply]
  calc _ = ((P.area ^ 2 / Real.pi ^ 2) * (Real.pi ^ 2 / P.area ^ 2)) *
        ((P.side2 ^ 2 + P.side1 ^ 2 +
          Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
            (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) / 2) := by
        rw [div_mul_div_cancel₀ hpi, div_self hA, one_mul]
    _ = _ := by ring

private lemma area_div_twelve_mul_etaMinus (P : Parallelogram) :
    (P.side2 ^ 2 + P.side1 ^ 2 -
        Real.sqrt ((P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
          4 * (-P.side1 * P.side2 * Real.cos P.angle) ^ 2)) / 2 =
      (P.area ^ 2 / 12) * etaMinus P := by
  have hdisc : (P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
      4 * (-P.side1 * P.side2 * Real.cos P.angle) ^ 2 =
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by ring
  have hA : P.area ^ 2 ≠ 0 := pow_ne_zero 2 P.area_pos.ne'
  rw [hdisc, etaMinus_apply]
  calc _ = ((P.area ^ 2 / 12) * (12 / P.area ^ 2)) *
        ((P.side2 ^ 2 + P.side1 ^ 2 -
          Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
            4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) / 2) := by
        rw [div_mul_div_cancel₀ (by norm_num : (12 : ℝ) ≠ 0), div_self hA, one_mul]
    _ = _ := by ring

private lemma cosTrial_dirichlet_eq_mul_l2 (P : Parallelogram) {α β μ : ℝ}
    (h1 : P.side2 ^ 2 * α +
      (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * β =
      (P.area ^ 2 / Real.pi ^ 2) * μ * α)
    (h2 : (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * α +
      P.side1 ^ 2 * β =
      (P.area ^ 2 / Real.pi ^ 2) * μ * β) :
    weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (cosTrial α β) (cosTrial α β) =
      μ * weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (cosTrial α β) (cosTrial α β) := by
  rw [weightedDirichletBilin_cosTrial, weightedL2Bilin_cosTrial]
  have hquad : P.side2 ^ 2 * α * α -
      (8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle * (α * β + α * β) +
      P.side1 ^ 2 * β * β =
      ((P.area ^ 2 / Real.pi ^ 2) * μ) * (α ^ 2 + β ^ 2) := by
    linear_combination α * h1 + β * h2
  rw [hquad]; have hpi := pow_ne_zero 2 Real.pi_ne_zero; have hA := P.area_pos.ne'
  field_simp [hpi, hA]

private lemma cosTrial_rayleigh_eq (P : Parallelogram) {α β μ : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (h1 : P.side2 ^ 2 * α +
      (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * β =
      (P.area ^ 2 / Real.pi ^ 2) * μ * α)
    (h2 : (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * α +
      P.side1 ^ 2 * β =
      (P.area ^ 2 / Real.pi ^ 2) * μ * β) :
    weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (cosTrial α β) (cosTrial α β) /
      weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (cosTrial α β) (cosTrial α β) = μ := by
  have hsq : 0 < α ^ 2 + β ^ 2 := by
    rcases hne with ha | hb
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg β]
    · linarith [sq_nonneg α, sq_pos_of_ne_zero hb]
  rw [cosTrial_dirichlet_eq_mul_l2 P h1 h2, weightedL2Bilin_cosTrial]
  have hpi := pow_ne_zero 2 Real.pi_ne_zero; have hA := P.area_pos.ne'
  field_simp [hpi, hA, hsq.ne']

private lemma cosTrial_dirichlet_pair_zero (P : Parallelogram) {α₁ β₁ α₂ β₂ μ : ℝ}
    (horth : α₁ * α₂ + β₁ * β₂ = 0)
    (h1 : P.side2 ^ 2 * α₂ +
      (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * β₂ =
      (P.area ^ 2 / Real.pi ^ 2) * μ * α₂)
    (h2 : (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * α₂ +
      P.side1 ^ 2 * β₂ =
      (P.area ^ 2 / Real.pi ^ 2) * μ * β₂) :
    weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (cosTrial α₁ β₁) (cosTrial α₂ β₂) = 0 := by
  rw [weightedDirichletBilin_cosTrial]
  have h0 : P.side2 ^ 2 * α₁ * α₂ -
      (8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) +
      P.side1 ^ 2 * β₁ * β₂ = 0 := by
    calc _ = α₁ * (P.side2 ^ 2 * α₂ +
              (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * β₂) +
            β₁ * ((-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle) * α₂ +
              P.side1 ^ 2 * β₂) := by ring
      _ = (P.area ^ 2 / Real.pi ^ 2) * μ * (α₁ * α₂ + β₁ * β₂) := by rw [h1, h2]; ring
      _ = 0 := by rw [horth, mul_zero]
  rw [h0, mul_zero]

private lemma affineTrial_rayleigh_eq (P : Parallelogram) {γ δ μ : ℝ} (hne : γ ≠ 0 ∨ δ ≠ 0)
    (h1 : P.side2 ^ 2 * γ + (-P.side1 * P.side2 * Real.cos P.angle) * δ =
      (P.area ^ 2 / 12) * μ * γ)
    (h2 : (-P.side1 * P.side2 * Real.cos P.angle) * γ + P.side1 ^ 2 * δ =
      (P.area ^ 2 / 12) * μ * δ) :
    weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial γ δ) (affineTrial γ δ) /
      weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (affineTrial γ δ) (affineTrial γ δ) = μ := by
  have hsq : 0 < γ ^ 2 + δ ^ 2 := by
    rcases hne with ha | hb
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg δ]
    · linarith [sq_nonneg γ, sq_pos_of_ne_zero hb]
  rw [weightedDirichletBilin_affineTrial, weightedL2Bilin_affineTrial]
  have hquad : P.side2 ^ 2 * γ ^ 2 - 2 * P.side1 * P.side2 * Real.cos P.angle * γ * δ +
      P.side1 ^ 2 * δ ^ 2 = ((P.area ^ 2 / 12) * μ) * (γ ^ 2 + δ ^ 2) := by
    linear_combination γ * h1 + δ * h2
  rw [hquad]; have hA := P.area_pos.ne'; field_simp [hA, hsq.ne']

/-- **Theorem 3.1 (Upper bounds, `\eqref{eq:mu2}`, `\eqref{eq:mu3}`, `\eqref{eq:mean}`)**:
for every parallelogram `P`,
`μ₂(P) ≤ min {λ₋(P), η₋(P)}`, `μ₃(P) ≤ λ₊(P)`, and
`(μ₂(P) + μ₃(P)) / 2 ≤ (π² / |P|²) ((ℓ₁² + ℓ₂²) / 2)`. -/
theorem theorem_parallel_bounds (P : Parallelogram) :
    mu2 P.toOpens ≤ min (lambdaMinus P) (etaMinus P) ∧
      mu3 P.toOpens ≤ lambdaPlus P ∧
      (mu2 P.toOpens + mu3 P.toOpens) / 2 ≤
        (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2) := by
  obtain ⟨α₁, β₁, α₂, β₂, hne₁, hne₂, horth, heig₁_0, heig₁_1, heig₂_0, heig₂_1⟩ :=
    exists_ortho_eigenvectors_symm2 (P.side2 ^ 2) (P.side1 ^ 2)
      (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle)
  have hμ₁_eq := area_div_pi_sq_mul_lambdaMinus P
  have hμ₂_eq := area_div_pi_sq_mul_lambdaPlus P
  have hray1 := cosTrial_rayleigh_eq P hne₁ (hμ₁_eq ▸ heig₁_0) (hμ₁_eq ▸ heig₁_1)
  have hray2 := cosTrial_rayleigh_eq P hne₂ (hμ₂_eq ▸ heig₂_0) (hμ₂_eq ▸ heig₂_1)
  have ha12 := cosTrial_dirichlet_pair_zero P horth (hμ₂_eq ▸ heig₂_0) (hμ₂_eq ▸ heig₂_1)
  have hb12 : weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) (cosTrial α₁ β₁) (cosTrial α₂ β₂) = 0 := by
    rw [weightedL2Bilin_cosTrial, horth, mul_zero]
  obtain ⟨hmu2_le_lam, hmu3_le_lam⟩ := neumannEigenvalue_one_two_le_para_ortho_pair P
    (cosTrial_ne_zero hne₁) (cosTrial_ne_zero hne₂)
    (cosTrial_ortho_const P α₁ β₁) (cosTrial_ortho_const P α₂ β₂) ha12 hb12
    (by rw [hray1, hray2]; exact lambdaMinus_le_lambdaPlus P)
  rw [hray1] at hmu2_le_lam; rw [hray2] at hmu3_le_lam
  obtain ⟨γ₁, δ₁, _, _, hne_a, _, _, heig_a0, heig_a1, _, _⟩ :=
    exists_ortho_eigenvectors_symm2 (P.side2 ^ 2) (P.side1 ^ 2)
      (-P.side1 * P.side2 * Real.cos P.angle)
  have hη₁_eq := area_div_twelve_mul_etaMinus P
  have hray_a := affineTrial_rayleigh_eq P hne_a (hη₁_eq ▸ heig_a0) (hη₁_eq ▸ heig_a1)
  have hmu2_le_eta := neumannEigenvalue_one_le_para_rayleigh P
    (affineTrial_ne_zero hne_a) (affineTrial_ortho_const P γ₁ δ₁)
  rw [hray_a] at hmu2_le_eta
  rw [mu2_apply, mu3_apply]
  refine ⟨le_min hmu2_le_lam hmu2_le_eta, hmu3_le_lam, ?_⟩
  linarith [lambdaMinus_add_lambdaPlus_div_two P]

/-- **Theorem 3.1 (`\eqref{eq:mu2}` equality characterization)**:
`μ₂(P) = min {λ₋(P), η₋(P)}` holds if and only if `P` is a rectangle, in which case
`μ₂(P) = λ₋(P) = π² / (max {ℓ₁, ℓ₂})²`. -/
theorem theorem_parallel_eq_mu2_iff (P : Parallelogram) :
    (mu2 P.toOpens = min (lambdaMinus P) (etaMinus P) ↔ P.IsRectangle) ∧
      (P.IsRectangle →
        mu2 P.toOpens = lambdaMinus P ∧
        lambdaMinus P = Real.pi ^ 2 / (max P.side1 P.side2) ^ 2) := by
  have hrect_imp : P.IsRectangle →
      mu2 P.toOpens = lambdaMinus P ∧
      lambdaMinus P = Real.pi ^ 2 / (max P.side1 P.side2) ^ 2 := fun hrect ↦
    ⟨(P.mu2_toOpens_of_isRectangle hrect).trans (rect_bounds_eq hrect).1.symm,
      (rect_bounds_eq hrect).1⟩
  refine ⟨⟨fun heq ↦ ?_, fun hrect ↦ ?_⟩, hrect_imp⟩
  · by_cases hsq : P.IsSquare
    · exact ((Parallelogram.isSquare_iff P).mp hsq).1
    · have hvol_pos : 0 < volume (unitSquareOpen : Set E2) := by
        rw [volume_unitSquareOpen_eq_one]; exact zero_lt_one
      have hvol_lt : volume (unitSquareOpen : Set E2) < ⊤ := by
        rw [volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top
      have hinv := neumannEigenvalue_para_eq_weighted P 1
      rcases min_cases (lambdaMinus P) (etaMinus P) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at heq
        obtain ⟨α₁, β₁, _, _, hne₁, _, _, heig₁_0, heig₁_1, _, _⟩ :=
          exists_ortho_eigenvectors_symm2 (P.side2 ^ 2) (P.side1 ^ 2)
            (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle)
        have hμ₁_eq := area_div_pi_sq_mul_lambdaMinus P
        have hray1 := cosTrial_rayleigh_eq P hne₁ (hμ₁_eq ▸ heig₁_0) (hμ₁_eq ▸ heig₁_1)
        have hw_eq : weightedEigenvalue unitSquareOpen
            (pullbackMatrix (paraToSquare P) (squareToPara P))
            (pullbackWeight (paraToSquare P) (squareToPara P))
            (paraPullbackElliptic P) (paraPullbackPosWeight P) 1 = lambdaMinus P := by
          rw [← hinv, ← mu2_apply, heq]
        have hmem := mem_weightedGenEigenspace_of_rayleigh_eq_one
          (paraPullbackElliptic P) (paraPullbackPosWeight P)
          hvol_pos hvol_lt (cosTrial_ne_zero hne₁) (cosTrial_ortho_const P α₁ β₁)
          (hray1.trans hw_eq.symm)
        rw [hw_eq] at hmem
        exact isRectangle_of_cosTrial_mem_weightedGenEigenspace P hne₁ (Or.inl rfl) hmem
      · rw [hmin] at heq
        obtain ⟨γ₁, δ₁, _, _, hne_a, _, _, heig_a0, heig_a1, _, _⟩ :=
          exists_ortho_eigenvectors_symm2 (P.side2 ^ 2) (P.side1 ^ 2)
            (-P.side1 * P.side2 * Real.cos P.angle)
        have hη₁_eq := area_div_twelve_mul_etaMinus P
        have hray_a := affineTrial_rayleigh_eq P hne_a (hη₁_eq ▸ heig_a0) (hη₁_eq ▸ heig_a1)
        have hw_eq : weightedEigenvalue unitSquareOpen
            (pullbackMatrix (paraToSquare P) (squareToPara P))
            (pullbackWeight (paraToSquare P) (squareToPara P))
            (paraPullbackElliptic P) (paraPullbackPosWeight P) 1 = etaMinus P := by
          rw [← hinv, ← mu2_apply, heq]
        have hmem := mem_weightedGenEigenspace_of_rayleigh_eq_one
          (paraPullbackElliptic P) (paraPullbackPosWeight P)
          hvol_pos hvol_lt (affineTrial_ne_zero hne_a) (affineTrial_ortho_const P γ₁ δ₁)
          (hray_a.trans hw_eq.symm)
        rw [hw_eq] at hmem
        exact False.elim (not_mem_weightedGenEigenspace_affineTrial P (etaMinus_pos P) hne_a hmem)
  · obtain ⟨hlm, _, hem⟩ := rect_bounds_eq hrect
    have hlt : lambdaMinus P < etaMinus P := by
      rw [hlm, hem]
      exact div_lt_div_of_pos_right pi_sq_lt_12 (sq_pos_of_pos (lt_max_of_lt_left P.side1_pos))
    rw [min_eq_left hlt.le, (hrect_imp hrect).1]

/-- **Theorem 3.1 (`\eqref{eq:mu3}` equality characterization)**:
for a parallelogram `P` with `ℓ₁ ≤ ℓ₂`, `μ₃(P) = λ₊(P)` holds if and only if `P` is a rectangle
with `ℓ₂ ≤ 2 ℓ₁`, in which case `μ₂(P) = π² / ℓ₂²` and `μ₃(P) = π² / ℓ₁²`. -/
theorem theorem_parallel_eq_mu3_iff (P : Parallelogram) (h12 : P.side1 ≤ P.side2) :
    (mu3 P.toOpens = lambdaPlus P ↔ P.IsRectangle ∧ P.side2 ≤ 2 * P.side1) ∧
      (P.IsRectangle ∧ P.side2 ≤ 2 * P.side1 →
        mu2 P.toOpens = Real.pi ^ 2 / P.side2 ^ 2 ∧
        mu3 P.toOpens = Real.pi ^ 2 / P.side1 ^ 2) := by
  have himp : P.IsRectangle ∧ P.side2 ≤ 2 * P.side1 →
      mu2 P.toOpens = Real.pi ^ 2 / P.side2 ^ 2 ∧
      mu3 P.toOpens = Real.pi ^ 2 / P.side1 ^ 2 := by
    rintro ⟨hrect, h21⟩
    have hmu2 := P.mu2_toOpens_of_isRectangle hrect; rw [max_eq_right h12] at hmu2
    have hmu3 := P.mu3_toOpens_of_isRectangle hrect; rw [min_eq_left h12, max_eq_right h12] at hmu3
    have hle : Real.pi ^ 2 / P.side1 ^ 2 ≤ 4 * Real.pi ^ 2 / P.side2 ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos P.side1_pos) (sq_pos_of_pos P.side2_pos)]
      have hsq_le : P.side2 ^ 2 ≤ (2 * P.side1) ^ 2 :=
        sq_le_sq' (by linarith [P.side2_pos]) h21
      have hprod : Real.pi ^ 2 * P.side2 ^ 2 ≤ Real.pi ^ 2 * (2 * P.side1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (sq_nonneg Real.pi)
      linarith [show Real.pi ^ 2 * (2 * P.side1) ^ 2 = 4 * Real.pi ^ 2 * P.side1 ^ 2 by ring]
    rw [min_eq_left hle] at hmu3; exact ⟨hmu2, hmu3⟩
  refine ⟨⟨fun heq ↦ ?_, fun ⟨hrect, h21⟩ ↦ ?_⟩, himp⟩
  · by_cases hsq : P.IsSquare
    · have hsq' := (Parallelogram.isSquare_iff P).mp hsq
      have hrh := (Parallelogram.isRhombus_iff P).mp hsq'.2
      exact ⟨hsq'.1, by linarith [P.side1_pos]⟩
    · have hlt : lambdaMinus P < lambdaPlus P :=
        lt_of_le_of_ne (lambdaMinus_le_lambdaPlus P)
          (fun h ↦ hsq (((remark_equality_lambda_eq P).1).mp h.symm))
      obtain ⟨α₁, β₁, α₂, β₂, hne₁, hne₂, horth, heig₁_0, heig₁_1, heig₂_0, heig₂_1⟩ :=
        exists_ortho_eigenvectors_symm2 (P.side2 ^ 2) (P.side1 ^ 2)
          (-(8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle)
      have hμ₁_eq := area_div_pi_sq_mul_lambdaMinus P
      have hμ₂_eq := area_div_pi_sq_mul_lambdaPlus P
      have hr₁ := cosTrial_dirichlet_eq_mul_l2 P (hμ₁_eq ▸ heig₁_0) (hμ₁_eq ▸ heig₁_1)
      have hr₂ := cosTrial_dirichlet_eq_mul_l2 P (hμ₂_eq ▸ heig₂_0) (hμ₂_eq ▸ heig₂_1)
      have ha12 := cosTrial_dirichlet_pair_zero P horth (hμ₂_eq ▸ heig₂_0) (hμ₂_eq ▸ heig₂_1)
      have hb12 : weightedL2Bilin unitSquareOpen
          (pullbackWeight (paraToSquare P) (squareToPara P))
          (paraPullbackPosWeight P) (cosTrial α₁ β₁) (cosTrial α₂ β₂) = 0 := by
        rw [weightedL2Bilin_cosTrial, horth, mul_zero]
      have hinv2 := neumannEigenvalue_para_eq_weighted P 2
      obtain ⟨c₁, hc₁_ne, ha_c₁, hb_c₁u₁, hb_c₁u₂⟩ :=
        exists_unit_ortho_cosTrial_pair P α₁ β₁ α₂ β₂
      have hmem := uPlus_mem_weightedGenEigenspace_of_mu3_eq P hlt
        hc₁_ne (cosTrial_ne_zero hne₁)
        ha_c₁ hb_c₁u₁ hb_c₁u₂
        hr₁ hr₂ ha12 hb12 (by rw [← hinv2, ← mu3_apply, heq])
      have hrect := isRectangle_of_cosTrial_mem_weightedGenEigenspace P hne₂ (Or.inr rfl) hmem
      refine ⟨hrect, ?_⟩
      have hmu3 := P.mu3_toOpens_of_isRectangle hrect
      rw [min_eq_left h12, max_eq_right h12] at hmu3
      have hlp := (rect_bounds_eq hrect).2.1; rw [min_eq_left h12] at hlp
      rw [hmu3, hlp, min_eq_left_iff] at heq
      rw [div_le_div_iff₀ (sq_pos_of_pos P.side1_pos) (sq_pos_of_pos P.side2_pos)] at heq
      have hsq_le : P.side2 ^ 2 ≤ (2 * P.side1) ^ 2 :=
        le_of_mul_le_mul_left (by linarith : Real.pi ^ 2 * P.side2 ^ 2 ≤
          Real.pi ^ 2 * (2 * P.side1) ^ 2) (sq_pos_of_pos Real.pi_pos)
      have hdiff : (P.side2 - 2 * P.side1) * (P.side2 + 2 * P.side1) ≤ 0 := by linarith
      have hsum_pos : 0 < P.side2 + 2 * P.side1 := by linarith [P.side1_pos, P.side2_pos]
      linarith [nonpos_of_mul_nonpos_left hdiff hsum_pos]
  · rw [(himp ⟨hrect, h21⟩).2, (rect_bounds_eq hrect).2.1, min_eq_left h12]

/-- **Theorem 3.1 (`\eqref{eq:mean}` equality characterization)**:
for a parallelogram `P` with `ℓ₁ ≤ ℓ₂`,
`(μ₂(P) + μ₃(P)) / 2 = (π² / |P|²) ((ℓ₁² + ℓ₂²) / 2)` holds if and only if `P` is a rectangle
with `ℓ₂ ≤ 2 ℓ₁`. -/
theorem theorem_parallel_eq_mean_iff (P : Parallelogram) (h12 : P.side1 ≤ P.side2) :
    (mu2 P.toOpens + mu3 P.toOpens) / 2 =
        (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2) ↔
      P.IsRectangle ∧ P.side2 ≤ 2 * P.side1 := by
  obtain ⟨h2_le, h3_le, _⟩ := theorem_parallel_bounds P
  have h2_lm : mu2 P.toOpens ≤ lambdaMinus P := le_trans h2_le (min_le_left _ _)
  rw [← lambdaMinus_add_lambdaPlus_div_two P]
  constructor
  · intro heq
    have h3_eq : mu3 P.toOpens = lambdaPlus P := by linarith
    exact ((theorem_parallel_eq_mu3_iff P h12).1).mp h3_eq
  · intro hcond
    have hrect := hcond.1
    have hmu2 := ((theorem_parallel_eq_mu2_iff P).2 hrect).1
    have hmu3 := ((theorem_parallel_eq_mu3_iff P h12).1).mpr hcond
    rw [hmu2, hmu3]

end Theorem3_1

end Papers.arxiv_2305_11799
