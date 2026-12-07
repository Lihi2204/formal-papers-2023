module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v4), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11799.Parallelograms

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Remarks, Corollaries, and Isoperimetric Inequalities for Parallelograms (Section 3b)

Formalizes Remarks 3.3–3.4, the Rhombus Corollary (Corollary 3.5), the scaling-invariant bound
Corollary 3.6 (`\eqref{eq:scalingInv}`), the parallelogram isoperimetric inequality Theorem 3.7,
and the area bound Corollary 3.8 from Section 3 of
Corentin Léna and Jonathan Rohleder, *"Estimates for the lowest Neumann eigenvalues of
parallelograms and domains of constant width"* (`arXiv:2305.11799v4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.remark_mu3_le_etaPlus`, `remark_lambdaPlus_lt_etaPlus`,
  `remark_pi_div_four_rhombus_comparison`: Remark 3.3 comparing `λ±` and `η±`.
* `Papers.arxiv_2305_11799.remark_sharpness`: Remark 3.4 exhibiting equality cases on squares
  and rectangles.
* `Papers.arxiv_2305_11799.corollary_rhombus`: Corollary 3.5 (Rhombus corollary) simplifying
  Theorem 3.1 when `ℓ₁ = ℓ₂`.
* `Papers.arxiv_2305_11799.corollary_scaling_inv`: Corollary 3.6 (scaling-invariant mean bound
  `\eqref{eq:scalingInv}`).
* `Papers.arxiv_2305_11799.theorem_parallel_isoperimetric`: Theorem 3.7 proving
  `μ₂(P) L(P)² ≤ 16 π²` with equality if and only if `P` is a square.
* `Papers.arxiv_2305_11799.corollary_parallel_area`: Corollary 3.8 proving `μ₂(P) |P| ≤ π²` with
  equality if and only if `P` is a square.

## Source correspondence

Corresponds to Section 3 (`main.tex:596-736`) of `main.tex`
(`arXiv:2305.11799v4`): Remarks 3.3–3.4 (`main.tex:596-605`), Corollaries 3.5–3.6
(`main.tex:609-634`), Theorem 3.7 (`main.tex:642-648`), and Corollary 3.8 (`main.tex:730-736`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Remarks 3.3 and 3.4 -/

section Remarks3_3And3_4

/-- **Remark 3.3 (first assertion)**: using orthogonal affine linear trial functions yields the
additional estimate `μ₃(P) ≤ η₊(P)` for every parallelogram `P`. -/
theorem remark_mu3_le_etaPlus (P : Parallelogram) : mu3 P.toOpens ≤ etaPlus P := by
  obtain ⟨γ₁, δ₁, γ₂, δ₂, hne₁, hne₂, horth, heig₁_0, heig₁_1, heig₂_0, heig₂_1⟩ :=
    exists_ortho_eigenvectors_symm2 (P.side2 ^ 2) (P.side1 ^ 2)
      (-P.side1 * P.side2 * Real.cos P.angle)
  have hdisc : (P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
      4 * (-P.side1 * P.side2 * Real.cos P.angle) ^ 2 =
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by ring
  have hA : P.area ^ 2 ≠ 0 := pow_ne_zero 2 P.area_pos.ne'
  have hη₁_eq : (P.side2 ^ 2 + P.side1 ^ 2 -
      Real.sqrt ((P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
        4 * (-P.side1 * P.side2 * Real.cos P.angle) ^ 2)) / 2 =
      (P.area ^ 2 / 12) * etaMinus P := by
    rw [hdisc, etaMinus_apply]
    calc _ = ((P.area ^ 2 / 12) * (12 / P.area ^ 2)) *
          ((P.side2 ^ 2 + P.side1 ^ 2 -
            Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
              4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) / 2) := by
          rw [div_mul_div_cancel₀ (by norm_num : (12 : ℝ) ≠ 0), div_self hA, one_mul]
      _ = _ := by ring
  have hη₂_eq : (P.side2 ^ 2 + P.side1 ^ 2 +
      Real.sqrt ((P.side2 ^ 2 - P.side1 ^ 2) ^ 2 +
        4 * (-P.side1 * P.side2 * Real.cos P.angle) ^ 2)) / 2 =
      (P.area ^ 2 / 12) * etaPlus P := by
    rw [hdisc, etaPlus_apply]
    calc _ = ((P.area ^ 2 / 12) * (12 / P.area ^ 2)) *
          ((P.side2 ^ 2 + P.side1 ^ 2 +
            Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
              4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)) / 2) := by
          rw [div_mul_div_cancel₀ (by norm_num : (12 : ℝ) ≠ 0), div_self hA, one_mul]
      _ = _ := by ring
  have hsq1 : 0 < γ₁ ^ 2 + δ₁ ^ 2 := by
    rcases hne₁ with ha | hb
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg δ₁]
    · linarith [sq_nonneg γ₁, sq_pos_of_ne_zero hb]
  have hsq2 : 0 < γ₂ ^ 2 + δ₂ ^ 2 := by
    rcases hne₂ with ha | hb
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg δ₂]
    · linarith [sq_nonneg γ₂, sq_pos_of_ne_zero hb]
  have hray1 : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial γ₁ δ₁) (affineTrial γ₁ δ₁) /
      weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (affineTrial γ₁ δ₁) (affineTrial γ₁ δ₁) = etaMinus P := by
    rw [weightedDirichletBilin_affineTrial, weightedL2Bilin_affineTrial]
    have h1 : P.side2 ^ 2 * γ₁ + (-P.side1 * P.side2 * Real.cos P.angle) * δ₁ =
        (P.area ^ 2 / 12) * etaMinus P * γ₁ := hη₁_eq ▸ heig₁_0
    have h2 : (-P.side1 * P.side2 * Real.cos P.angle) * γ₁ + P.side1 ^ 2 * δ₁ =
        (P.area ^ 2 / 12) * etaMinus P * δ₁ := hη₁_eq ▸ heig₁_1
    have hquad : P.side2 ^ 2 * γ₁ ^ 2 - 2 * P.side1 * P.side2 * Real.cos P.angle * γ₁ * δ₁ +
        P.side1 ^ 2 * δ₁ ^ 2 = ((P.area ^ 2 / 12) * etaMinus P) * (γ₁ ^ 2 + δ₁ ^ 2) := by
      linear_combination γ₁ * h1 + δ₁ * h2
    rw [hquad]; field_simp [P.area_pos.ne', hsq1.ne']
    exact mul_div_cancel_left₀ _ P.area_pos.ne'
  have hray2 : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial γ₂ δ₂) (affineTrial γ₂ δ₂) /
      weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackPosWeight P) (affineTrial γ₂ δ₂) (affineTrial γ₂ δ₂) = etaPlus P := by
    rw [weightedDirichletBilin_affineTrial, weightedL2Bilin_affineTrial]
    have h1 : P.side2 ^ 2 * γ₂ + (-P.side1 * P.side2 * Real.cos P.angle) * δ₂ =
        (P.area ^ 2 / 12) * etaPlus P * γ₂ := hη₂_eq ▸ heig₂_0
    have h2 : (-P.side1 * P.side2 * Real.cos P.angle) * γ₂ + P.side1 ^ 2 * δ₂ =
        (P.area ^ 2 / 12) * etaPlus P * δ₂ := hη₂_eq ▸ heig₂_1
    have hquad : P.side2 ^ 2 * γ₂ ^ 2 - 2 * P.side1 * P.side2 * Real.cos P.angle * γ₂ * δ₂ +
        P.side1 ^ 2 * δ₂ ^ 2 = ((P.area ^ 2 / 12) * etaPlus P) * (γ₂ ^ 2 + δ₂ ^ 2) := by
      linear_combination γ₂ * h1 + δ₂ * h2
    rw [hquad]; field_simp [P.area_pos.ne', hsq2.ne']
    exact mul_div_cancel_left₀ _ P.area_pos.ne'
  have ha12 : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial γ₁ δ₁) (affineTrial γ₂ δ₂) = 0 := by
    rw [weightedDirichletBilin_affineTrial_pair]
    have h1 : P.side2 ^ 2 * γ₂ + (-P.side1 * P.side2 * Real.cos P.angle) * δ₂ =
        (P.area ^ 2 / 12) * etaPlus P * γ₂ := hη₂_eq ▸ heig₂_0
    have h2 : (-P.side1 * P.side2 * Real.cos P.angle) * γ₂ + P.side1 ^ 2 * δ₂ =
        (P.area ^ 2 / 12) * etaPlus P * δ₂ := hη₂_eq ▸ heig₂_1
    have h0 : P.side2 ^ 2 * γ₁ * γ₂ -
        P.side1 * P.side2 * Real.cos P.angle * (γ₁ * δ₂ + γ₂ * δ₁) +
        P.side1 ^ 2 * δ₁ * δ₂ = 0 := by
      calc _ = γ₁ * (P.side2 ^ 2 * γ₂ + (-P.side1 * P.side2 * Real.cos P.angle) * δ₂) +
              δ₁ * ((-P.side1 * P.side2 * Real.cos P.angle) * γ₂ + P.side1 ^ 2 * δ₂) := by ring
        _ = (P.area ^ 2 / 12) * etaPlus P * (γ₁ * γ₂ + δ₁ * δ₂) := by rw [h1, h2]; ring
        _ = 0 := by rw [horth, mul_zero]
    rw [h0, mul_zero]
  have hb12 : weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) (affineTrial γ₁ δ₁) (affineTrial γ₂ δ₂) = 0 := by
    rw [weightedL2Bilin_affineTrial_pair, horth, mul_zero]
  have heta_le : etaMinus P ≤ etaPlus P := by
    rw [etaMinus_apply, etaPlus_apply]
    have hcoef : 0 ≤ 6 / P.area ^ 2 := by positivity
    have hsqrt : 0 ≤ Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) := Real.sqrt_nonneg _
    nlinarith
  obtain ⟨_, hmu3_le⟩ := neumannEigenvalue_one_two_le_para_ortho_pair P
    (affineTrial_ne_zero hne₁) (affineTrial_ne_zero hne₂)
    (affineTrial_ortho_const P γ₁ δ₁) (affineTrial_ortho_const P γ₂ δ₂) ha12 hb12
    (hray1.trans_le (heta_le.trans_eq hray2.symm))
  rw [mu3_apply]
  exact hmu3_le.trans_eq hray2

/-- **Remark 3.3 (second assertion)**: `λ₊(P) < η₊(P)` holds strictly for every parallelogram `P`,
so `\eqref{eq:mu3}` is always sharper than `μ₃(P) ≤ η₊(P)`. -/
theorem remark_lambdaPlus_lt_etaPlus (P : Parallelogram) : lambdaPlus P < etaPlus P := by
  rw [lambdaPlus_apply, etaPlus_apply]
  have h256 : 256 / Real.pi ^ 4 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith [pi_pow_four_gt_64]
  have hrad_le : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 ≤
      (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 + 4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by
    have hnn : 0 ≤ P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 := by positivity
    nlinarith
  have hsqrt_le : Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
      (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) ≤
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) :=
    Real.sqrt_le_sqrt hrad_le
  have hsum_pos : 0 < P.side1 ^ 2 + P.side2 ^ 2 +
      Real.sqrt ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2) := by
    have := P.side1_pos; have := P.side2_pos; have := Real.sqrt_nonneg
      ((P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2)
    positivity
  have hcoef_lt : Real.pi ^ 2 / (2 * P.area ^ 2) < 6 / P.area ^ 2 := by
    rw [div_lt_div_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos P.area_pos))
      (sq_pos_of_pos P.area_pos)]
    nlinarith [pi_sq_lt_12, sq_pos_of_pos P.area_pos]
  nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg P.area)]

/-- **Remark 3.3 (third assertion)**: for a rhombus with `ℓ₁ = ℓ₂ = 1` and angle `φ = π / 4`,
`λ₋ = (π² - 8 / √2) / |P|² > (12 - 12 / √2) / |P|² = η₋`, showing that `η₋` can be strictly
smaller than `λ₋`. -/
theorem remark_pi_div_four_rhombus_comparison (P : Parallelogram)
    (h1 : P.side1 = 1) (h2 : P.side2 = 1) (hang : P.angle = Real.pi / 4) :
    lambdaMinus P = (Real.pi ^ 2 - 8 / Real.sqrt 2) / P.area ^ 2 ∧
      etaMinus P = (12 - 12 / Real.sqrt 2) / P.area ^ 2 ∧
      etaMinus P < lambdaMinus P := by
  have hcos_sq : Real.cos P.angle ^ 2 = 1 / 2 := by
    rw [hang, Real.cos_pi_div_four]; ring_nf; norm_num
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlm : lambdaMinus P = (Real.pi ^ 2 - 8 / Real.sqrt 2) / P.area ^ 2 := by
    rw [lambdaMinus_apply, h1, h2, hcos_sq]
    have hrad : Real.sqrt ((1 ^ 2 - 1 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * 1 ^ 2 * 1 ^ 2 * (1 / 2)) = 8 * Real.sqrt 2 / Real.pi ^ 2 := by
      have harg : (1 ^ 2 - 1 ^ 2 : ℝ) ^ 2 +
          (256 / Real.pi ^ 4) * 1 ^ 2 * 1 ^ 2 * (1 / 2) =
          (8 * Real.sqrt 2 / Real.pi ^ 2) ^ 2 := by
        have hpi4 : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
        calc (1 ^ 2 - 1 ^ 2 : ℝ) ^ 2 +
              (256 / Real.pi ^ 4) * 1 ^ 2 * 1 ^ 2 * (1 / 2)
            = 128 / Real.pi ^ 4 := by ring
          _ = (64 * Real.sqrt 2 ^ 2) / (Real.pi ^ 2) ^ 2 := by rw [hsqrt2_sq]; ring
          _ = (8 * Real.sqrt 2 / Real.pi ^ 2) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [hrad]
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hA2 : P.area ^ 2 ≠ 0 := pow_ne_zero 2 P.area_pos.ne'
    calc (Real.pi ^ 2 / (2 * P.area ^ 2)) * (1 ^ 2 + 1 ^ 2 - 8 * Real.sqrt 2 / Real.pi ^ 2)
        = (Real.pi ^ 2 - 4 * Real.sqrt 2) / P.area ^ 2 := by field_simp [hpi2, hA2]; ring
      _ = (Real.pi ^ 2 - 4 * Real.sqrt 2 ^ 2 / Real.sqrt 2) / P.area ^ 2 := by
          field_simp [hsqrt2_pos.ne']
      _ = (Real.pi ^ 2 - 8 / Real.sqrt 2) / P.area ^ 2 := by rw [hsqrt2_sq]; ring
  have hem : etaMinus P = (12 - 12 / Real.sqrt 2) / P.area ^ 2 := by
    rw [etaMinus_apply, h1, h2, hcos_sq]
    have hrad : Real.sqrt ((1 ^ 2 - 1 ^ 2) ^ 2 + 4 * 1 ^ 2 * 1 ^ 2 * (1 / 2)) = Real.sqrt 2 := by
      congr 1; ring
    rw [hrad]
    calc (6 / P.area ^ 2) * (1 ^ 2 + 1 ^ 2 - Real.sqrt 2)
        = (12 - 6 * Real.sqrt 2) / P.area ^ 2 := by ring
      _ = (12 - 6 * Real.sqrt 2 ^ 2 / Real.sqrt 2) / P.area ^ 2 := by
          field_simp [hsqrt2_pos.ne']
      _ = (12 - 12 / Real.sqrt 2) / P.area ^ 2 := by rw [hsqrt2_sq]; ring
  refine ⟨hlm, hem, ?_⟩
  rw [hlm, hem]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos P.area_pos)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv : 4 / Real.sqrt 2 = 2 * Real.sqrt 2 := by
    calc 4 / Real.sqrt 2 = 2 * Real.sqrt 2 ^ 2 / Real.sqrt 2 := by rw [hsqrt2_sq]; ring
      _ = 2 * Real.sqrt 2 := by field_simp [hsqrt2_pos.ne']
  have hdiff : (Real.pi ^ 2 - 8 / Real.sqrt 2) - (12 - 12 / Real.sqrt 2) =
      Real.pi ^ 2 - 12 + 4 / Real.sqrt 2 := by ring
  linarith [show (3.14 : ℝ) ^ 2 < Real.pi ^ 2 by nlinarith]

/-- **Remark 3.4**: the estimates in Theorem 3.1 are sharp, attaining equality on squares and on
non-square rectangles with `ℓ₂ ≤ 2 ℓ₁`. -/
theorem remark_sharpness :
    (∃ P : Parallelogram, P.IsSquare ∧
      mu2 P.toOpens = min (lambdaMinus P) (etaMinus P) ∧
      mu3 P.toOpens = lambdaPlus P ∧
      (mu2 P.toOpens + mu3 P.toOpens) / 2 =
        (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2)) ∧
    (∃ P : Parallelogram, P.IsRectangle ∧ ¬ P.IsSquare ∧
      P.side1 ≤ P.side2 ∧ P.side2 ≤ 2 * P.side1 ∧
      mu2 P.toOpens = min (lambdaMinus P) (etaMinus P) ∧
      mu3 P.toOpens = lambdaPlus P ∧
      (mu2 P.toOpens + mu3 P.toOpens) / 2 =
        (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2)) := by
  let Q : Parallelogram := ⟨0, !₂[1, 0], !₂[0, 1], by norm_num⟩
  have hQ_rect : Q.IsRectangle := by
    rw [Parallelogram.isRectangle_iff, PiLp.inner_apply, Fin.sum_univ_two]; simp [Q]
  have hQ_side1 : Q.side1 = 1 := by
    rw [Parallelogram.side1_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Q]
  have hQ_side2 : Q.side2 = 1 := by
    rw [Parallelogram.side2_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Q]
  have hQ_sq : Q.IsSquare :=
    (Parallelogram.isSquare_iff Q).mpr
      ⟨hQ_rect, by rw [Parallelogram.isRhombus_iff, hQ_side1, hQ_side2]⟩
  let R : Parallelogram := ⟨0, !₂[1, 0], !₂[0, 2], by norm_num⟩
  have hR_rect : R.IsRectangle := by
    rw [Parallelogram.isRectangle_iff, PiLp.inner_apply, Fin.sum_univ_two]; simp [R]
  have hR_side1 : R.side1 = 1 := by
    rw [Parallelogram.side1_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [R]
  have hR_side2 : R.side2 = 2 := by
    rw [Parallelogram.side2_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [R, Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Matrix.cons_val_one, Real.norm_ofNat, zero_add]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨⟨Q, hQ_sq,
      ((theorem_parallel_eq_mu2_iff Q).1).mpr hQ_rect,
      ((theorem_parallel_eq_mu3_iff Q (by linarith [hQ_side1, hQ_side2])).1).mpr
        ⟨hQ_rect, by linarith [hQ_side1, hQ_side2]⟩,
      (theorem_parallel_eq_mean_iff Q (by linarith [hQ_side1, hQ_side2])).mpr
        ⟨hQ_rect, by linarith [hQ_side1, hQ_side2]⟩⟩,
    ⟨R, hR_rect, fun hsq ↦ by
        have := (Parallelogram.isRhombus_iff R).mp ((Parallelogram.isSquare_iff R).mp hsq).2
        linarith [hR_side1, hR_side2],
      by linarith [hR_side1, hR_side2], by linarith [hR_side1, hR_side2],
      ((theorem_parallel_eq_mu2_iff R).1).mpr hR_rect,
      ((theorem_parallel_eq_mu3_iff R (by linarith [hR_side1, hR_side2])).1).mpr
        ⟨hR_rect, by linarith [hR_side1, hR_side2]⟩,
      (theorem_parallel_eq_mean_iff R (by linarith [hR_side1, hR_side2])).mpr
        ⟨hR_rect, by linarith [hR_side1, hR_side2]⟩⟩⟩

end Remarks3_3And3_4

/-! ### Corollaries 3.5 and 3.6 (Rhombus and Scaling-Invariant Bounds) -/

section Corollaries3_5And3_6

/-- **Corollary 3.5 (Rhombus corollary)**: if `P` is a rhombus of side length `ℓ = P.side1` and
angle `φ = P.angle`, then
`μ₂(P) ≤ min { (π² / |P|²) ℓ² (1 - (8 / π²) |cos φ|), (12 / |P|²) ℓ² (1 - |cos φ|) }`,
`μ₃(P) ≤ (π² / |P|²) ℓ² (1 + (8 / π²) |cos φ|)`, and
`(μ₂(P) + μ₃(P)) / 2 ≤ (π² / |P|²) ℓ²`, with equality in each bound if and only if `P` is a
square. -/
theorem corollary_rhombus (P : Parallelogram) (hrhomb : P.IsRhombus) :
    (mu2 P.toOpens ≤ min
        ((Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 * (1 - (8 / Real.pi ^ 2) * |Real.cos P.angle|))
        ((12 / P.area ^ 2) * P.side1 ^ 2 * (1 - |Real.cos P.angle|)) ∧
      (mu2 P.toOpens = min
        ((Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 * (1 - (8 / Real.pi ^ 2) * |Real.cos P.angle|))
        ((12 / P.area ^ 2) * P.side1 ^ 2 * (1 - |Real.cos P.angle|)) ↔ P.IsSquare)) ∧
    (mu3 P.toOpens ≤
        (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 * (1 + (8 / Real.pi ^ 2) * |Real.cos P.angle|) ∧
      (mu3 P.toOpens =
        (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 * (1 + (8 / Real.pi ^ 2) * |Real.cos P.angle|) ↔
          P.IsSquare)) ∧
    ((mu2 P.toOpens + mu3 P.toOpens) / 2 ≤ (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 ∧
      ((mu2 P.toOpens + mu3 P.toOpens) / 2 = (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 ↔
        P.IsSquare)) := by
  have hℓ : P.side2 = P.side1 := ((Parallelogram.isRhombus_iff P).mp hrhomb).symm
  have hlm : lambdaMinus P =
      (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 * (1 - (8 / Real.pi ^ 2) * |Real.cos P.angle|) := by
    rw [lambdaMinus_apply, hℓ]
    have hrad : Real.sqrt ((P.side1 ^ 2 - P.side1 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side1 ^ 2 * Real.cos P.angle ^ 2) =
        ((16 / Real.pi ^ 2) * P.side1 ^ 2 * |Real.cos P.angle|) := by
      have harg : (P.side1 ^ 2 - P.side1 ^ 2) ^ 2 +
          (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side1 ^ 2 * Real.cos P.angle ^ 2 =
          ((16 / Real.pi ^ 2) * P.side1 ^ 2 * |Real.cos P.angle|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [hrad]; ring
  have hem : etaMinus P = (12 / P.area ^ 2) * P.side1 ^ 2 * (1 - |Real.cos P.angle|) := by
    rw [etaMinus_apply, hℓ]
    have hrad : Real.sqrt ((P.side1 ^ 2 - P.side1 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side1 ^ 2 * Real.cos P.angle ^ 2) =
        2 * P.side1 ^ 2 * |Real.cos P.angle| := by
      have harg : (P.side1 ^ 2 - P.side1 ^ 2) ^ 2 +
          4 * P.side1 ^ 2 * P.side1 ^ 2 * Real.cos P.angle ^ 2 =
          (2 * P.side1 ^ 2 * |Real.cos P.angle|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [hrad]; ring
  have hlp : lambdaPlus P =
      (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 * (1 + (8 / Real.pi ^ 2) * |Real.cos P.angle|) := by
    rw [lambdaPlus_apply, hℓ]
    have hrad : Real.sqrt ((P.side1 ^ 2 - P.side1 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side1 ^ 2 * Real.cos P.angle ^ 2) =
        ((16 / Real.pi ^ 2) * P.side1 ^ 2 * |Real.cos P.angle|) := by
      have harg : (P.side1 ^ 2 - P.side1 ^ 2) ^ 2 +
          (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side1 ^ 2 * Real.cos P.angle ^ 2 =
          ((16 / Real.pi ^ 2) * P.side1 ^ 2 * |Real.cos P.angle|) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [hrad]; ring
  have hmean : (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2) =
      (Real.pi ^ 2 / P.area ^ 2) * P.side1 ^ 2 := by rw [hℓ]; ring
  have hsq_iff : (P.IsRectangle ∧ P.side2 ≤ 2 * P.side1) ↔ P.IsSquare := by
    rw [Parallelogram.isSquare_iff]
    exact ⟨fun ⟨hrect, _⟩ ↦ ⟨hrect, hrhomb⟩, fun ⟨hrect, _⟩ ↦ ⟨hrect, by linarith [P.side1_pos]⟩⟩
  obtain ⟨hb2, hb3, hbm⟩ := theorem_parallel_bounds P
  rw [hlm, hem] at hb2; rw [hlp] at hb3; rw [hmean] at hbm
  refine ⟨⟨hb2, ?_⟩, ⟨hb3, ?_⟩, ⟨hbm, ?_⟩⟩
  · rw [← hlm, ← hem, ((theorem_parallel_eq_mu2_iff P).1), Parallelogram.isSquare_iff]
    exact ⟨fun hrect ↦ ⟨hrect, hrhomb⟩, fun ⟨hrect, _⟩ ↦ hrect⟩
  · rw [← hlp, ((theorem_parallel_eq_mu3_iff P (by linarith)).1), hsq_iff]
  · rw [← hmean, theorem_parallel_eq_mean_iff P (by linarith), hsq_iff]

/-- **Corollary 3.6 (`\eqref{eq:scalingInv}`)**: for every parallelogram `P` with
`S := √(ℓ₁² + ℓ₂²)`,
`((μ₂(P) + μ₃(P)) / 2) (|P|² / S²) ≤ π² / 2`, with equality when `ℓ₁ ≤ ℓ₂` if and only if
`P` is a rectangle with `ℓ₂ ≤ 2 ℓ₁`. -/
theorem corollary_scaling_inv (P : Parallelogram) :
    ((mu2 P.toOpens + mu3 P.toOpens) / 2) *
        (P.area ^ 2 / (Real.sqrt (P.side1 ^ 2 + P.side2 ^ 2)) ^ 2) ≤ Real.pi ^ 2 / 2 ∧
      (P.side1 ≤ P.side2 →
        (((mu2 P.toOpens + mu3 P.toOpens) / 2) *
            (P.area ^ 2 / (Real.sqrt (P.side1 ^ 2 + P.side2 ^ 2)) ^ 2) = Real.pi ^ 2 / 2 ↔
          P.IsRectangle ∧ P.side2 ≤ 2 * P.side1)) := by
  have hS_sq : (Real.sqrt (P.side1 ^ 2 + P.side2 ^ 2)) ^ 2 = P.side1 ^ 2 + P.side2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hS_pos : 0 < P.side1 ^ 2 + P.side2 ^ 2 := by positivity [P.side1_pos, P.side2_pos]
  have hA_pos : 0 < P.area ^ 2 := sq_pos_of_pos P.area_pos
  have hA : P.area ^ 2 ≠ 0 := hA_pos.ne'
  have hS : P.side1 ^ 2 + P.side2 ^ 2 ≠ 0 := hS_pos.ne'
  rw [hS_sq]
  have hid : (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2) *
      (P.area ^ 2 / (P.side1 ^ 2 + P.side2 ^ 2)) = Real.pi ^ 2 / 2 := by
    calc _ = (Real.pi ^ 2 / 2) *
          ((P.area ^ 2 / (P.side1 ^ 2 + P.side2 ^ 2)) *
            ((P.side1 ^ 2 + P.side2 ^ 2) / P.area ^ 2)) := by ring
      _ = Real.pi ^ 2 / 2 := by rw [div_mul_div_cancel₀ hS, div_self hA, mul_one]
  refine ⟨?_, fun h12 ↦ ?_⟩
  · obtain ⟨_, _, hmean⟩ := theorem_parallel_bounds P
    have hmul := mul_le_mul_of_nonneg_right hmean (div_nonneg hA_pos.le hS_pos.le)
    linarith
  · rw [← theorem_parallel_eq_mean_iff P h12]
    constructor
    · intro heq
      have hmul := congrArg (fun x ↦ x * ((P.side1 ^ 2 + P.side2 ^ 2) / P.area ^ 2)) heq
      rw [mul_assoc, div_mul_div_cancel₀ hS, div_self hA, mul_one] at hmul
      calc (mu2 P.toOpens + mu3 P.toOpens) / 2
          = (Real.pi ^ 2 / 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / P.area ^ 2) := hmul
        _ = (Real.pi ^ 2 / P.area ^ 2) * ((P.side1 ^ 2 + P.side2 ^ 2) / 2) := by ring
    · intro heq; rw [heq]; exact hid

end Corollaries3_5And3_6

/-! ### Theorem 3.7 and Corollary 3.8 (Isoperimetric and Area Inequalities) -/

section Theorem3_7AndCorollary3_8

private lemma isoperimetric_ab_bound {a b M : ℝ} (ha_nn : 0 ≤ a) (hb_pos : 0 < b)
    (hab_le1 : a ^ 2 + b ^ 2 ≤ 1)
    (hfirst : M ≤ (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 *
      (a ^ 2 + b ^ 2 + 1 -
        Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2)))
    (hsecond : M ≤ (24 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 *
      (a ^ 2 + b ^ 2 + 1 - Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2))) :
    M ≤ 16 * Real.pi ^ 2 ∧ (M = 16 * Real.pi ^ 2 → a = 0 ∧ a ^ 2 + b ^ 2 = 1) := by
  have hsqrt3_gt : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 1.7321 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7321)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h64_lt : 64 / Real.pi ^ 4 < 1 := by
    rw [div_lt_one (by positivity)]; exact pi_pow_four_gt_64
  by_cases hc1 : Real.sqrt (1 - 64 / Real.pi ^ 4) < b
  · have hb2_gt : 1 - 64 / Real.pi ^ 4 < b ^ 2 := by
      have h := Real.sq_sqrt (by linarith : 0 ≤ 1 - 64 / Real.pi ^ 4)
      have hsq_lt : (Real.sqrt (1 - 64 / Real.pi ^ 4)) ^ 2 < b ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - 64 / Real.pi ^ 4), hb_pos]) hc1
      linarith
    have hrad_ge : (a ^ 2 + 1 - b ^ 2) ^ 2 ≤
        (a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2 := by
      have hid : (a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2 -
          (a ^ 2 + 1 - b ^ 2) ^ 2 = 4 * a ^ 2 * (b ^ 2 - (1 - 64 / Real.pi ^ 4)) := by ring
      have hnn : 0 ≤ 4 * a ^ 2 * (b ^ 2 - (1 - 64 / Real.pi ^ 4)) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) (sub_nonneg.mpr hb2_gt.le)
      linarith
    have hsqrt_ge : a ^ 2 + 1 - b ^ 2 ≤
        Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2) := by
      rw [← Real.sqrt_sq (by linarith [sq_nonneg a] : 0 ≤ a ^ 2 + 1 - b ^ 2)]
      exact Real.sqrt_le_sqrt hrad_ge
    have hstep1 : M ≤ 4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
      have hsub : a ^ 2 + b ^ 2 + 1 -
          Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2) ≤ 2 * b ^ 2 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub
        (by positivity : 0 ≤ (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2)
      refine hfirst.trans (hmul.trans_eq ?_)
      field_simp [hb_pos.ne']; ring
    have hr_le1 : Real.sqrt (a ^ 2 + b ^ 2) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hab_le1
    have hstep2 : 4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 ≤ 16 * Real.pi ^ 2 := by
      have hsq_le : (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 ≤ 4 := by
        have h1 : 1 + Real.sqrt (a ^ 2 + b ^ 2) ≤ 2 := by linarith
        have h0 : 0 ≤ 1 + Real.sqrt (a ^ 2 + b ^ 2) := by positivity
        calc (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) h1
          _ = 4 := by norm_num
      calc 4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 ≤ 4 * Real.pi ^ 2 * 4 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 16 * Real.pi ^ 2 := by ring
    refine ⟨le_trans hstep1 hstep2, fun heq ↦ ?_⟩
    have h2eq : 4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = 16 * Real.pi ^ 2 := by
      linarith
    have hr1 : Real.sqrt (a ^ 2 + b ^ 2) = 1 := by
      have hpi2 : 4 * Real.pi ^ 2 ≠ 0 := by positivity
      have hsq4 : (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = 4 :=
        mul_left_cancel₀ hpi2
          (by linarith : 4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 =
            4 * Real.pi ^ 2 * 4)
      have hdiff0 : (1 + Real.sqrt (a ^ 2 + b ^ 2) - 2) *
          (1 + Real.sqrt (a ^ 2 + b ^ 2) + 2) = 0 := by linarith
      have hpos2 : 1 + Real.sqrt (a ^ 2 + b ^ 2) + 2 ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp hdiff0).resolve_right hpos2]
    have hab1 : a ^ 2 + b ^ 2 = 1 := by
      have := congrArg (fun x ↦ x ^ 2) hr1; rw [Real.sq_sqrt (by positivity), one_pow] at this
      exact this
    have h1eq : M = (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 *
        (a ^ 2 + b ^ 2 + 1 -
          Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2)) := by
      have hsub : a ^ 2 + b ^ 2 + 1 -
          Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2) ≤ 2 * b ^ 2 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub
        (by positivity : 0 ≤ (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2)
      have hEq : (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 * (2 * b ^ 2) =
          4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        field_simp [hb_pos.ne']; ring
      linarith
    have hsub_eq : a ^ 2 + b ^ 2 + 1 -
        Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2) = 2 * b ^ 2 := by
      have hpos_pref : 0 < (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        positivity [Real.pi_pos, hb_pos, Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
      have h4 : (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 *
          (a ^ 2 + b ^ 2 + 1 -
            Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2)) =
          (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 * (2 * b ^ 2) := by
        calc _ = M := h1eq.symm
          _ = 4 * Real.pi ^ 2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by linarith
          _ = (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 * (2 * b ^ 2) := by
              field_simp [hb_pos.ne']; ring
      exact mul_left_cancel₀ hpos_pref.ne' h4
    have hrad_eq : (a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2 =
        (a ^ 2 + 1 - b ^ 2) ^ 2 := by
      have hs : Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2) =
          a ^ 2 + 1 - b ^ 2 := by linarith
      have := congrArg (fun x ↦ x ^ 2) hs; rw [Real.sq_sqrt (by positivity)] at this; exact this
    have ha0 : a = 0 := by
      have hid' : (a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2 -
          (a ^ 2 + 1 - b ^ 2) ^ 2 = 4 * a ^ 2 * (b ^ 2 - (1 - 64 / Real.pi ^ 4)) := by ring
      have hid : 4 * a ^ 2 * (b ^ 2 - (1 - 64 / Real.pi ^ 4)) = 0 := by linarith [hrad_eq, hid']
      have hpos_b : 0 < b ^ 2 - (1 - 64 / Real.pi ^ 4) := sub_pos.mpr hb2_gt
      have h4a : 4 * a ^ 2 = 0 := (mul_eq_zero.mp hid).resolve_right hpos_b.ne'
      have ha2 : a ^ 2 = 0 := (mul_eq_zero.mp h4a).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp ha2
    exact ⟨ha0, hab1⟩
  · by_cases hc2 : Real.sqrt (a ^ 2 + b ^ 2) < Real.pi / Real.sqrt 3 - 1
    · have hrad_ge : (a ^ 2 + 1 - b ^ 2) ^ 2 ≤ (a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2 := by
        have hid : (a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2 - (a ^ 2 + 1 - b ^ 2) ^ 2 =
            4 * a ^ 2 * b ^ 2 := by ring
        have hnn : 0 ≤ 4 * a ^ 2 * b ^ 2 := by positivity
        linarith
      have hsqrt_ge : a ^ 2 + 1 - b ^ 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2) := by
        rw [← Real.sqrt_sq (by linarith [sq_nonneg a] : 0 ≤ a ^ 2 + 1 - b ^ 2)]
        exact Real.sqrt_le_sqrt hrad_ge
      have hstep : M ≤ 48 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        have hsub : a ^ 2 + b ^ 2 + 1 - Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2) ≤
            2 * b ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsub
          (by positivity : 0 ≤ (24 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2)
        refine hsecond.trans (hmul.trans_eq ?_)
        field_simp [hb_pos.ne']; ring
      have hstrict : 48 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 < 16 * Real.pi ^ 2 := by
        have h1 : 1 + Real.sqrt (a ^ 2 + b ^ 2) < Real.pi / Real.sqrt 3 := by linarith
        have h2 : (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 < (Real.pi / Real.sqrt 3) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2), Real.pi_pos, hsqrt3_pos]) h1
        have h3 : (Real.pi / Real.sqrt 3) ^ 2 = Real.pi ^ 2 / 3 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
        linarith
      exact ⟨(hstep.trans_lt hstrict).le, fun heq ↦ by linarith⟩
    · push Not at hc1 hc2
      generalize hr_def : Real.sqrt (a ^ 2 + b ^ 2) = r
      rw [hr_def] at hsecond
      have hr_nn : 0 ≤ r := hr_def ▸ Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := by rw [← hr_def]; exact Real.sq_sqrt (by positivity)
      have hr_le1 : r ≤ 1 := by
        rw [← hr_def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hab_le1
      have ha_lt_r : a < r := by
        have hsq : a ^ 2 < r ^ 2 := by linarith [sq_pos_of_pos hb_pos]
        by_contra hle; push Not at hle
        have := sq_le_sq' (by linarith) hle; linarith
      have hb_le_sq : b ^ 2 ≤ 1 - 64 / Real.pi ^ 4 := by
        have h := Real.sq_sqrt (by linarith : 0 ≤ 1 - 64 / Real.pi ^ 4)
        have hsq_le : b ^ 2 ≤ (Real.sqrt (1 - 64 / Real.pi ^ 4)) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - 64 / Real.pi ^ 4), hb_pos]) hc1
        linarith
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hr_gt : (0.812 : ℝ) < r := by
        have : (1.812 : ℝ) * Real.sqrt 3 < Real.pi := by linarith
        have : (1.812 : ℝ) < Real.pi / Real.sqrt 3 := (lt_div_iff₀ hsqrt3_pos).mpr this
        linarith
      have hpi2_gt : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := sq_lt_sq' (by linarith) hpi_gt
      have hpi2_lt : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hpi_lt
      have hpi4_lt : Real.pi ^ 4 < 100 := by
        have h1 : Real.pi ^ 2 < 10 := by linarith [show (3.15 : ℝ) ^ 2 < 10 by norm_num]
        have h2 : (Real.pi ^ 2) ^ 2 < 10 ^ 2 := sq_lt_sq' (by linarith) h1
        linarith [show (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 by ring]
      have h64_gt' : 0.64 < 64 / Real.pi ^ 4 := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have ha_gt : 12 / Real.pi ^ 2 + 1 - Real.pi / Real.sqrt 3 < a := by
        have ha2_gt : (0.29 : ℝ) < a ^ 2 := by
          have hr2_gt : (0.812 : ℝ) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hr_gt
          linarith [show (0.29 : ℝ) + 0.36 < (0.812 : ℝ) ^ 2 by norm_num]
        have hbound_lt : 12 / Real.pi ^ 2 + 1 - Real.pi / Real.sqrt 3 < 0.41 := by
          have h1 : 12 / Real.pi ^ 2 < 1.22 := by
            rw [div_lt_iff₀ (by positivity)]; linarith
          have h2 : (1.812 : ℝ) < Real.pi / Real.sqrt 3 := by
            rw [lt_div_iff₀ hsqrt3_pos]; linarith
          linarith
        by_contra hle; push Not at hle
        have hnn : 0 ≤ 12 / Real.pi ^ 2 + 1 - Real.pi / Real.sqrt 3 := by
          have h12 : (1.208 : ℝ) < 12 / Real.pi ^ 2 := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          have hdiv_lt : Real.pi / Real.sqrt 3 < 1.819 := by
            rw [div_lt_iff₀ hsqrt3_pos]; linarith
          linarith
        have := sq_le_sq' (by linarith) hle
        have h41_sq : (0.41 : ℝ) ^ 2 < 0.29 := by norm_num
        have hb_sq_lt : (12 / Real.pi ^ 2 + 1 - Real.pi / Real.sqrt 3) ^ 2 < (0.41 : ℝ) ^ 2 :=
          sq_lt_sq' (by linarith) hbound_lt
        linarith
      have hrad_ge : (r ^ 2 + 1 - 2 * (r - a)) ^ 2 ≤ (r ^ 2 - 1) ^ 2 + 4 * a ^ 2 := by
        have hid : (r ^ 2 - 1) ^ 2 + 4 * a ^ 2 - (r ^ 2 + 1 - 2 * (r - a)) ^ 2 =
            4 * (r - a) * (1 - r) ^ 2 := by ring
        have hnn : 0 ≤ 4 * (r - a) * (1 - r) ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha_lt_r.le)) (sq_nonneg _)
        linarith
      have hsqrt_ge : r ^ 2 + 1 - 2 * (r - a) ≤
          Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2) := by
        have hnn : 0 ≤ r ^ 2 + 1 - 2 * (r - a) := by
          have h1r : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
          linarith [show r ^ 2 + 1 - 2 * (r - a) = (r - 1) ^ 2 + 2 * a by ring]
        rw [← hr_sq, ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hrad_ge
      have hstep : M ≤ 48 * (1 + r) ^ 2 / (r + a) := by
        have hsub : a ^ 2 + b ^ 2 + 1 - Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2) ≤
            2 * (r - a) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsub
          (by positivity : 0 ≤ (24 / b ^ 2) * (1 + r) ^ 2)
        have hb_fac : b ^ 2 = (r - a) * (r + a) := by
          linarith [show (r - a) * (r + a) = r ^ 2 - a ^ 2 by ring]
        refine hsecond.trans (hmul.trans_eq ?_)
        have hsub_ne : (r - a) ≠ 0 := (sub_pos.mpr ha_lt_r).ne'
        have hsum_ne : (r + a) ≠ 0 :=
          (add_pos_of_pos_of_nonneg (lt_of_le_of_lt ha_nn ha_lt_r) ha_nn).ne'
        rw [hb_fac]; field_simp [hsub_ne, hsum_ne]; ring
      have hra_gt : 12 / Real.pi ^ 2 < r + a := by linarith
      have hra_pos : 0 < r + a := lt_trans (by positivity) hra_gt
      have hstrict : 48 * (1 + r) ^ 2 / (r + a) < 16 * Real.pi ^ 2 := by
        rw [div_lt_iff₀ hra_pos]
        have hnum : 48 * (1 + r) ^ 2 ≤ 192 := by
          have hsq : (1 + r) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
          linarith
        have hden : 192 < 16 * Real.pi ^ 2 * (r + a) := by
          have := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hra_gt
          linarith [show 16 * Real.pi ^ 2 * (r + a) = 16 * (Real.pi ^ 2 * (r + a)) by ring]
        linarith
      exact ⟨(hstep.trans_lt hstrict).le, fun heq ↦ by linarith⟩

private theorem parallel_isoperimetric_of_le (P : Parallelogram) (h12 : P.side1 ≤ P.side2) :
    mu2 P.toOpens * (planarPerimeter P.toOpens) ^ 2 ≤ 16 * Real.pi ^ 2 ∧
      (mu2 P.toOpens * (planarPerimeter P.toOpens) ^ 2 = 16 * Real.pi ^ 2 ↔ P.IsSquare) := by
  rw [P.planarPerimeter_toOpens, Parallelogram.perimeter_apply]
  generalize ha_def : (P.side1 / P.side2) * |Real.cos P.angle| = a
  generalize hb_def : (P.side1 / P.side2) * Real.sin P.angle = b
  have hℓ₂ : 0 < P.side2 := P.side2_pos
  have ha_nn : 0 ≤ a := ha_def ▸ mul_nonneg (div_nonneg P.side1_pos.le hℓ₂.le) (abs_nonneg _)
  have hsin_pos : 0 < Real.sin P.angle :=
    pos_of_mul_pos_right (P.area_eq_mul_sin_angle ▸ P.area_pos)
      (mul_nonneg P.side1_pos.le P.side2_pos.le)
  have hb_pos : 0 < b := hb_def ▸ mul_pos (div_pos P.side1_pos hℓ₂) hsin_pos
  have hab_sq : a ^ 2 + b ^ 2 = (P.side1 / P.side2) ^ 2 := by
    rw [← ha_def, ← hb_def]
    calc ((P.side1 / P.side2) * |Real.cos P.angle|) ^ 2 +
          ((P.side1 / P.side2) * Real.sin P.angle) ^ 2
        = (P.side1 / P.side2) ^ 2 * (Real.cos P.angle ^ 2 + Real.sin P.angle ^ 2) := by
            rw [mul_pow, mul_pow, sq_abs]; ring
      _ = (P.side1 / P.side2) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hab_le1 : a ^ 2 + b ^ 2 ≤ 1 := by
    rw [hab_sq, div_pow, div_le_one (sq_pos_of_pos hℓ₂)]
    exact sq_le_sq' (by linarith [P.side1_pos]) h12
  have hr_eq : Real.sqrt (a ^ 2 + b ^ 2) = P.side1 / P.side2 := by
    rw [hab_sq, Real.sqrt_sq (div_nonneg P.side1_pos.le hℓ₂.le)]
  have harea_eq : P.area = P.side2 ^ 2 * b := by
    rw [P.area_eq_mul_sin_angle, ← hb_def]; field_simp [hℓ₂.ne']
  have hperim_eq : 2 * (P.side1 + P.side2) = 2 * P.side2 * (1 + Real.sqrt (a ^ 2 + b ^ 2)) := by
    rw [hr_eq]; field_simp [hℓ₂.ne']; ring
  have hsq_iff_ab : P.IsSquare ↔ a = 0 ∧ a ^ 2 + b ^ 2 = 1 := by
    rw [Parallelogram.isSquare_iff, P.isRectangle_iff_cos_angle_eq_zero,
      Parallelogram.isRhombus_iff, hab_sq]
    constructor
    · rintro ⟨hcos, hrh⟩
      refine ⟨by rw [← ha_def, hcos, abs_zero, mul_zero], ?_⟩
      rw [hrh, div_self hℓ₂.ne', one_pow]
    · rintro ⟨ha0, hr1⟩
      have hcos0 : Real.cos P.angle = 0 := by
        rw [← ha_def] at ha0
        rcases mul_eq_zero.mp ha0 with h0 | h0
        · exfalso; exact (div_pos P.side1_pos hℓ₂).ne' h0
        · exact abs_eq_zero.mp h0
      have hrh : P.side1 = P.side2 := by
        have h1 : P.side1 ^ 2 = P.side2 ^ 2 := by
          rw [div_pow, div_eq_one_iff_eq (sq_pos_of_pos hℓ₂).ne'] at hr1; exact hr1
        have hdiff0 : (P.side1 - P.side2) * (P.side1 + P.side2) = 0 := by linarith
        have hsum_ne : P.side1 + P.side2 ≠ 0 := (add_pos P.side1_pos hℓ₂).ne'
        linarith [(mul_eq_zero.mp hdiff0).resolve_right hsum_ne]
      exact ⟨hcos0, hrh⟩
  have hident1 : P.side1 ^ 2 + P.side2 ^ 2 = P.side2 ^ 2 * (a ^ 2 + b ^ 2 + 1) := by
    rw [hab_sq, div_pow, mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hℓ₂).ne', mul_one]
  have hfirst : mu2 P.toOpens * (2 * (P.side1 + P.side2)) ^ 2 ≤
      (2 * Real.pi ^ 2 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 *
        (a ^ 2 + b ^ 2 + 1 -
          Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2)) := by
    have hmu2 := le_trans (theorem_parallel_bounds P).1 (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hmu2 (sq_nonneg (2 * (P.side1 + P.side2)))
    refine hmul.trans_eq ?_
    rw [lambdaMinus_apply, harea_eq, hperim_eq]
    have hident2 : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        (256 / Real.pi ^ 4) * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 =
        (P.side2 ^ 2) ^ 2 * ((a ^ 2 + b ^ 2 - 1) ^ 2 + (256 / Real.pi ^ 4) * a ^ 2) := by
      rw [hab_sq, ← ha_def, mul_pow, sq_abs, div_pow]; field_simp [hℓ₂.ne']
    rw [hident1, hident2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    field_simp [hb_pos.ne', hℓ₂.ne']
  have hsecond : mu2 P.toOpens * (2 * (P.side1 + P.side2)) ^ 2 ≤
      (24 / b ^ 2) * (1 + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 *
        (a ^ 2 + b ^ 2 + 1 - Real.sqrt ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2)) := by
    have hmu2 := le_trans (theorem_parallel_bounds P).1 (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hmu2 (sq_nonneg (2 * (P.side1 + P.side2)))
    refine hmul.trans_eq ?_
    rw [etaMinus_apply, harea_eq, hperim_eq]
    have hident2 : (P.side1 ^ 2 - P.side2 ^ 2) ^ 2 +
        4 * P.side1 ^ 2 * P.side2 ^ 2 * Real.cos P.angle ^ 2 =
        (P.side2 ^ 2) ^ 2 * ((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * a ^ 2) := by
      rw [hab_sq, ← ha_def, mul_pow, sq_abs, div_pow]; field_simp [hℓ₂.ne']
    rw [hident1, hident2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    field_simp [hb_pos.ne', hℓ₂.ne']; ring
  obtain ⟨hle, heq_imp⟩ := isoperimetric_ab_bound ha_nn hb_pos hab_le1 hfirst hsecond
  refine ⟨hle, ⟨fun heq ↦ hsq_iff_ab.mpr (heq_imp heq), fun hsq ↦ ?_⟩⟩
  rw [P.mu2_toOpens_of_isSquare hsq,
    (Parallelogram.isRhombus_iff P).mp ((Parallelogram.isSquare_iff P).mp hsq).2]
  have h2 : P.side2 ^ 2 ≠ 0 := pow_ne_zero 2 P.side2_pos.ne'
  calc (Real.pi ^ 2 / P.side2 ^ 2) * (2 * (P.side2 + P.side2)) ^ 2
      = 16 * Real.pi ^ 2 * (P.side2 ^ 2 / P.side2 ^ 2) := by ring
    _ = 16 * Real.pi ^ 2 := by rw [div_self h2, mul_one]

/-- **Theorem 3.7**: among all parallelograms of fixed
perimeter, the square is the unique maximizer of `μ₂(P)`:
`μ₂(P) L(P)² ≤ 16 π²`, with equality if and only if `P` is a square. -/
theorem theorem_parallel_isoperimetric (P : Parallelogram) :
    mu2 P.toOpens * (planarPerimeter P.toOpens) ^ 2 ≤ 16 * Real.pi ^ 2 ∧
      (mu2 P.toOpens * (planarPerimeter P.toOpens) ^ 2 = 16 * Real.pi ^ 2 ↔ P.IsSquare) := by
  rcases le_total P.side1 P.side2 with h12 | h21
  · exact parallel_isoperimetric_of_le P h12
  · let P' : Parallelogram := ⟨P.origin, P.v₂, P.v₁, fun h0 ↦ P.det_ne_zero (by linarith)⟩
    have h12' : P'.side1 ≤ P'.side2 := by
      simp only [Parallelogram.side1_apply, Parallelogram.side2_apply, P']
      rw [Parallelogram.side2_apply, Parallelogram.side1_apply] at h21; exact h21
    have hset : P'.toOpens = P.toOpens := by
      ext x; simp only [Parallelogram.coe_toOpens, Parallelogram.mem_set_iff, P']
      exact ⟨fun ⟨s, t, hs0, hs1, ht0, ht1, hx⟩ ↦
          ⟨t, s, ht0, ht1, hs0, hs1, by rw [hx, add_assoc, add_comm (s • P.v₂), ← add_assoc]⟩,
        fun ⟨s, t, hs0, hs1, ht0, ht1, hx⟩ ↦
          ⟨t, s, ht0, ht1, hs0, hs1, by rw [hx, add_assoc, add_comm (s • P.v₁), ← add_assoc]⟩⟩
    have hsq : P'.IsSquare ↔ P.IsSquare := by
      simp only [Parallelogram.isSquare_iff, Parallelogram.isRectangle_iff,
        Parallelogram.isRhombus_iff, Parallelogram.side1_apply, Parallelogram.side2_apply, P']
      rw [real_inner_comm]; tauto
    have hres := parallel_isoperimetric_of_le P' h12'
    rw [hset, hsq] at hres; exact hres

/-- **Corollary 3.8 (Area corollary)**: among all parallelograms of fixed area, the square is the
unique maximizer of `μ₂(P)`:
`μ₂(P) |P| ≤ π²`, with equality if and only if `P` is a square. -/
theorem corollary_parallel_area (P : Parallelogram) :
    mu2 P.toOpens * planarArea P.toOpens ≤ Real.pi ^ 2 ∧
      (mu2 P.toOpens * planarArea P.toOpens = Real.pi ^ 2 ↔ P.IsSquare) := by
  rw [P.planarArea_toOpens]
  have h16_area :
      16 * P.area ≤ P.perimeter ^ 2 ∧ (16 * P.area = P.perimeter ^ 2 ↔ P.IsSquare) := by
    rw [Parallelogram.perimeter_apply, P.area_eq_mul_sin_angle]
    have hsin_le1 : Real.sin P.angle ≤ 1 := Real.sin_le_one P.angle
    have hdiff : (2 * (P.side1 + P.side2)) ^ 2 - 16 * (P.side1 * P.side2 * Real.sin P.angle) =
        4 * ((P.side1 - P.side2) ^ 2 + 4 * P.side1 * P.side2 * (1 - Real.sin P.angle)) := by ring
    have hterm1 : 0 ≤ (P.side1 - P.side2) ^ 2 := sq_nonneg _
    have hterm2 : 0 ≤ 4 * P.side1 * P.side2 * (1 - Real.sin P.angle) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.side1_pos.le) P.side2_pos.le)
        (sub_nonneg.mpr hsin_le1)
    refine ⟨by linarith, ?_⟩
    rw [Parallelogram.isSquare_iff, P.isRectangle_iff_cos_angle_eq_zero,
      Parallelogram.isRhombus_iff]
    constructor
    · intro heq
      have h0 :
          (P.side1 - P.side2) ^ 2 + 4 * P.side1 * P.side2 * (1 - Real.sin P.angle) = 0 := by
        linarith
      have hrh : P.side1 = P.side2 := by
        have : (P.side1 - P.side2) ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hsin1 : Real.sin P.angle = 1 := by
        have hprod0 : 4 * P.side1 * P.side2 * (1 - Real.sin P.angle) = 0 := by linarith
        have hpos_pref : 0 < 4 * P.side1 * P.side2 :=
          mul_pos (mul_pos (by norm_num) P.side1_pos) P.side2_pos
        have h1sin : 1 - Real.sin P.angle = 0 :=
          (mul_eq_zero.mp hprod0).resolve_left hpos_pref.ne'
        linarith
      have hcos0 : Real.cos P.angle = 0 := by
        have hsin2 : Real.sin P.angle ^ 2 = 1 := by rw [hsin1]; ring
        nlinarith [Real.sin_sq_add_cos_sq P.angle]
      exact ⟨hcos0, hrh⟩
    · rintro ⟨hcos0, hrh⟩
      have hsin_nn : 0 ≤ Real.sin P.angle := by
        rw [P.angle_apply]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
          (InnerProductGeometry.angle_le_pi _ _)
      have hsin1 : Real.sin P.angle = 1 := by
        have hcos2 : Real.cos P.angle ^ 2 = 0 := by rw [hcos0]; ring
        nlinarith [Real.sin_sq_add_cos_sq P.angle]
      rw [hrh, hsin1]; ring
  obtain ⟨hiso, hiso_iff⟩ := theorem_parallel_isoperimetric P
  rw [P.planarPerimeter_toOpens] at hiso hiso_iff
  have hmu2_nn : 0 ≤ mu2 P.toOpens := by
    rw [mu2_apply]; exact TauCeti.PDE.neumannEigenvalue_nonneg _ _
  have hbound : mu2 P.toOpens * P.area ≤ Real.pi ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h16_area.1 hmu2_nn
    linarith
  refine ⟨hbound, ⟨fun heq ↦ ?_, fun hsq ↦ ?_⟩⟩
  · have hperim_eq : mu2 P.toOpens * P.perimeter ^ 2 = 16 * Real.pi ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h16_area.1 hmu2_nn
      linarith
    exact hiso_iff.mp hperim_eq
  · rw [P.mu2_toOpens_of_isSquare hsq, P.area_eq_mul_sin_angle]
    have hsq' := (Parallelogram.isSquare_iff P).mp hsq
    have hcos0 := (P.isRectangle_iff_cos_angle_eq_zero).mp hsq'.1
    have hsin_nn : 0 ≤ Real.sin P.angle := by
      rw [P.angle_apply]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)
    have hsin1 : Real.sin P.angle = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq P.angle, show Real.cos P.angle ^ 2 = 0 by rw [hcos0]; ring]
    rw [(Parallelogram.isRhombus_iff P).mp hsq'.2, hsin1]
    have h2 : P.side2 ^ 2 ≠ 0 := pow_ne_zero 2 P.side2_pos.ne'
    calc (Real.pi ^ 2 / P.side2 ^ 2) * (P.side2 * P.side2 * 1)
        = Real.pi ^ 2 * (P.side2 ^ 2 / P.side2 ^ 2) := by ring
      _ = Real.pi ^ 2 := by rw [div_self h2, mul_one]

end Theorem3_7AndCorollary3_8

end Papers.arxiv_2305_11799
