module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Amari, Takeru Matsuda,
   "Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations",
   arXiv:2307.12508, https://arxiv.org/abs/2307.12508v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12508.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wasserstein Covariance Robustness and Wasserstein--Cramér--Rao Inequality

Formalization of Section 6 and Appendix A of Amari and Matsuda (2023),
*Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations*
(`arXiv:2307.12508`):

- Theorem 4: the Wasserstein covariance matrix characterizes the leading
  `O(σ²)` sensitivity of the estimator covariance under additive independent isotropic noise
  `X̃ = X + σ W`, up to the Laplacian covariance correction
  `(1/2)(Cov(θ̂_a, Δθ̂_b) + Cov(θ̂_b, Δθ̂_a))`, which vanishes identically when each `Δθ̂_a` is
  constant (e.g. for quadratic estimators).
- Appendix A (`\eqref{eq:WCR}`): Cauchy--Schwarz proof of the Wasserstein--Cramér--Rao matrix
  inequality `Var^W_θ[θ̂] ⪰ J(θ) G_W(θ)⁻¹ J(θ)ᵀ`, together with an explicit `2 × 2` counterexample
  for the transposed right-hand side `J(θ)ᵀ G_W(θ)⁻¹ J(θ)` printed in `\eqref{eq:WCR}`.

## Main declarations

- `hessianEntry`, `cleanCov`, `noisyCov`, `covOf`: coordinate Hessian entries, clean and
  noise-perturbed estimator covariances, and scalar covariance.
- `tendsto_noisy_mean_sub_div_sq`, `tendsto_noisy_prod_sub_div_sq`: first- and second-order
  noise perturbation expansions (`IGWS_v3.tex:860-868`).
- `wassersteinCov_eq_noise_sensitivity`, `wassersteinCov_eq_noise_sensitivity_of_const_laplacian`:
  Theorem 4.
- `integral_inner_sq_le_of_quad_nonneg`, `wassersteinCramerRao_quadForm`,
  `wassersteinCramerRao_posSemidef`: Appendix A Wasserstein--Cramér--Rao inequality
  (`\eqref{eq:WCR}`).
- `wassersteinCramerRao_printed_transpose_counterexample`: concrete witness for the transpose
  discrepancy in `README.md#formalization-notes`.

## Source correspondence

- `IGWS_v3.tex`, Section 6 (`\label{sec:robust}`, lines 812--877)
  and Appendix A (`\eqref{CS}`--`\eqref{eq:WCR}`, lines 1192--1248).

## Formalization Notes

- In `\eqref{eq:WCR}` (line 821) and lines 1241--1245 of `IGWS_v3.tex`, with
  `J_{ab} = ∂_{θ_b} E_θ[θ̂_a]`, the matrix product is printed as `Jᵀ G_W⁻¹ J` instead of
  `J G_W⁻¹ Jᵀ`; see `wassersteinCramerRao_printed_transpose_counterexample` and
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2307_12508

section Robustness

variable {d m : ℕ}

/-- Second partial derivative `∂²φ / (∂x_i ∂x_j)(x)` defined as the `j`-th directional derivative
of the `i`-th gradient component. -/
def hessianEntry (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : ℝ :=
  fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient φ y i) x (EuclideanSpace.single j 1)

lemma hessianEntry_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    hessianEntry φ x i j =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient φ y i) x (EuclideanSpace.single j 1) :=
  rfl

lemma laplacianVec_eq_sum_hessianEntry_diag (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    laplacianVec φ x = ∑ i : Fin d, hessianEntry φ x i i := rfl

/-- Scalar covariance `∫ x, f x * g x ∂P - (∫ x, f x ∂P) * (∫ x, g x ∂P)` under measure `P`. -/
def covOf {α : Type*} [MeasurableSpace α] (P : Measure α) (f g : α → ℝ) : ℝ :=
  (∫ x, f x * g x ∂P) - (∫ x, f x ∂P) * (∫ x, g x ∂P)

lemma covOf_def {α : Type*} [MeasurableSpace α] (P : Measure α) (f g : α → ℝ) :
    covOf P f g = (∫ x, f x * g x ∂P) - (∫ x, f x ∂P) * (∫ x, g x ∂P) := rfl

lemma covOf_const_right {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (f : α → ℝ) (c : ℝ) :
    covOf P f (fun _ ↦ c) = 0 := by
  simp [covOf, integral_mul_const]

lemma covOf_const_left {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (c : ℝ) (g : α → ℝ) :
    covOf P (fun _ ↦ c) g = 0 := by
  simp [covOf, integral_const_mul]

/-- Clean estimator covariance matrix `Var_P[est]_{ab} = Cov_P(est_a(X), est_b(X))`. -/
def cleanCov (P : Measure (EuclideanSpace ℝ (Fin d)))
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ covOf P (fun x ↦ est x a) (fun x ↦ est x b)

/-- Noise-perturbed estimator covariance matrix `Var_{P ⊗ Q}[est(X + σ W)]_{ab}` for
independent `X ~ P` and standardized noise `W ~ Q`. -/
def noisyCov (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (σ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦
    covOf (P.prod Q) (fun p ↦ est (p.1 + σ • p.2) a) (fun p ↦ est (p.1 + σ • p.2) b)

/-- Second-order Taylor expansion bundle for a smooth estimator component `φ : ℝ^d → ℝ` with
cubic remainder `|φ(x + z) - (φ(x) + ⟪∇φ(x), z⟫ + (1/2) ∑_{i,j} H_{ij}(x) z_i z_j)| ≤ C ‖z‖³`. -/
structure HasSecondOrderTaylorBound (φ : EuclideanSpace ℝ (Fin d) → ℝ) where
  /-- Uniform cubic Taylor remainder constant. -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  taylor_le : ∀ x z : EuclideanSpace ℝ (Fin d),
    |φ (x + z) - (φ x + inner (𝕜 := ℝ) (gradient φ x) z +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianEntry φ x i j * z i * z j)| ≤
      bound * ‖z‖ ^ 3

/-- Regularity and moment bundle for an estimator `est : ℝ^d → ℝ^m` and clean law `P` used in
Theorem 4. -/
structure HasRobustnessMoments (P : Measure (EuclideanSpace ℝ (Fin d)))
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) where
  /-- Second-order Taylor bound for each estimator coordinate. -/
  taylor : ∀ a : Fin m, HasSecondOrderTaylorBound (fun x ↦ est x a)
  integrable_est : ∀ a : Fin m, Integrable (fun x ↦ est x a) P
  integrable_est_mul : ∀ a b : Fin m, Integrable (fun x ↦ est x a * est x b) P
  integrable_grad : ∀ (a : Fin m) (i : Fin d),
    Integrable (fun x ↦ gradient (fun y ↦ est y a) x i) P
  integrable_abs_est : ∀ a : Fin m, Integrable (fun x ↦ |est x a|) P
  integrable_abs_grad : ∀ (a : Fin m) (i : Fin d),
    Integrable (fun x ↦ |gradient (fun y ↦ est y a) x i|) P
  integrable_est_mul_grad : ∀ (a b : Fin m) (i : Fin d),
    Integrable (fun x ↦ est x a * gradient (fun y ↦ est y b) x i) P
  integrable_grad_mul_grad : ∀ (a b : Fin m) (i j : Fin d),
    Integrable (fun x ↦
      gradient (fun y ↦ est y a) x i * gradient (fun y ↦ est y b) x j) P
  integrable_hess : ∀ (a : Fin m) (i j : Fin d),
    Integrable (fun x ↦ hessianEntry (fun y ↦ est y a) x i j) P
  integrable_abs_hess : ∀ (a : Fin m) (i j : Fin d),
    Integrable (fun x ↦ |hessianEntry (fun y ↦ est y a) x i j|) P
  integrable_est_mul_hess : ∀ (a b : Fin m) (i j : Fin d),
    Integrable (fun x ↦ est x a * hessianEntry (fun y ↦ est y b) x i j) P
  integrable_grad_mul_hess : ∀ (a b : Fin m) (i j k : Fin d),
    Integrable (fun x ↦
      |gradient (fun y ↦ est y a) x i| * |hessianEntry (fun y ↦ est y b) x j k|) P
  integrable_hess_mul_hess : ∀ (a b : Fin m) (i j k l : Fin d),
    Integrable (fun x ↦
      |hessianEntry (fun y ↦ est y a) x i j| * |hessianEntry (fun y ↦ est y b) x k l|) P

/-- Standardized isotropic noise conditions on `Q`: `E[W] = 0`, `E[W_i W_j] = δ_{ij}`, and
finite sixth moment `E[‖W‖^6] < ∞` (so moments of order `1` through `6` are integrable). -/
structure IsIsotropicNoise (Q : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  integrable_coord : ∀ i : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) Q
  mean_zero : ∀ i : Fin d, ∫ w : EuclideanSpace ℝ (Fin d), w i ∂Q = 0
  integrable_coord_mul : ∀ i j : Fin d,
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ w i * w j) Q
  cov_identity : ∀ i j : Fin d,
    ∫ w : EuclideanSpace ℝ (Fin d), w i * w j ∂Q = if i = j then 1 else 0
  integrable_norm_pow_six : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 6) Q

lemma IsIsotropicNoise.integrable_norm_pow {Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q] (hQ : IsIsotropicNoise Q) {k : ℕ} (hk : k ≤ 6) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ k) Q := by
  refine (hQ.integrable_norm_pow_six.add (integrable_const (1 : ℝ))).mono'
    (by fun_prop) ?_
  filter_upwards with w
  have hw := norm_nonneg w
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw k)]
  change ‖w‖ ^ k ≤ ‖w‖ ^ 6 + 1
  by_cases hw1 : ‖w‖ ≤ 1
  · have : ‖w‖ ^ k ≤ 1 := pow_le_one₀ hw hw1
    linarith [pow_nonneg hw 6]
  · push Not at hw1
    have : ‖w‖ ^ k ≤ ‖w‖ ^ 6 := pow_le_pow_right₀ hw1.le hk
    linarith

private lemma inner_eq_sum_coords (u v : EuclideanSpace ℝ (Fin d)) :
    inner (𝕜 := ℝ) u v = ∑ i : Fin d, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma abs_coord_le_norm (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |w i| ≤ ‖w‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i

private lemma integral_finset_sum_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∑ i ∈ s, ∫ x, f i x ∂μ) = ∫ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hint, heq⟩ := ih hfs
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact hfa.add hint
    · rw [Finset.sum_insert ha, heq, ← integral_add hfa hint]
      congr 1; ext x; rw [Finset.sum_insert ha]

private def taylorLin (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, gradient φ x i * w i

private def taylorQuad (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, hessianEntry φ x i j * w i * w j

private def taylorApprox (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x + σ * taylorLin φ x w + (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φ x w

private lemma abs_sub_taylorApprox_le {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : HasSecondOrderTaylorBound φ) (σ : ℝ) (x w : EuclideanSpace ℝ (Fin d)) :
    |φ (x + σ • w) - taylorApprox φ σ x w| ≤ hT.bound * |σ| ^ 3 * ‖w‖ ^ 3 := by
  have h0 := hT.taylor_le x (σ • w)
  have hlin : inner (𝕜 := ℝ) (gradient φ x) (σ • w) = σ * taylorLin φ x w := by
    rw [inner_eq_sum_coords, taylorLin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hquad :
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianEntry φ x i j * (σ • w) i * (σ • w) j =
      (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φ x w := by
    simp only [taylorQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin, hquad] at h0
  simpa [taylorApprox, norm_smul, Real.norm_eq_abs, mul_pow, mul_assoc] using h0

private lemma abs_taylorLin_le (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    |taylorLin φ x w| ≤ (∑ i : Fin d, |gradient φ x i|) * ‖w‖ := by
  calc
    |taylorLin φ x w| ≤ ∑ i : Fin d, |gradient φ x i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |gradient φ x i| * |w i| := by simp [abs_mul]
    _ ≤ ∑ i : Fin d, |gradient φ x i| * ‖w‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (abs_coord_le_norm w i) (abs_nonneg _)
    _ = (∑ i : Fin d, |gradient φ x i|) * ‖w‖ := (Finset.sum_mul _ _ _).symm

private lemma abs_taylorQuad_le (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    |taylorQuad φ x w| ≤ (∑ i : Fin d, ∑ j : Fin d, |hessianEntry φ x i j|) * ‖w‖ ^ 2 := by
  calc
    |taylorQuad φ x w|
      ≤ ∑ i : Fin d, |∑ j : Fin d, hessianEntry φ x i j * w i * w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |hessianEntry φ x i j * w i * w j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |hessianEntry φ x i j| * ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, sq, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul (abs_coord_le_norm w i) (abs_coord_le_norm w j)
          (abs_nonneg _) (norm_nonneg w)
    _ = (∑ i : Fin d, ∑ j : Fin d, |hessianEntry φ x i j|) * ‖w‖ ^ 2 := by
        simp [Finset.sum_mul]

/-- First-order noisy expectation expansion (`IGWS_v3.tex:860-862`):
`E[θ̂_a(X + σ W)] = E[θ̂_a(X)] + (1/2) E[Δθ̂_a(X)] σ² + O(|σ|³)`. -/
theorem tendsto_noisy_mean_sub_div_sq
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hP : HasRobustnessMoments P est) (hQ : IsIsotropicNoise Q)
    (h_int_noisy : ∀ (a : Fin m) (σ : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ est (p.1 + σ • p.2) a)
      (P.prod Q))
    (a : Fin m) :
    Tendsto (fun σ : ℝ ↦
        ((∫ p, est (p.1 + σ • p.2) a ∂(P.prod Q)) - ∫ x, est x a ∂P) / σ ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ x, laplacianVec (fun y ↦ est y a) x ∂P)) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ est x a
  obtain ⟨C, hC0, hTay⟩ := hP.taylor a
  have hQ3 := hQ.integrable_norm_pow (by decide : 3 ≤ 6)
  have hbound : ∀ σ : ℝ,
      |(∫ p, φ (p.1 + σ • p.2) ∂(P.prod Q)) - (∫ x, φ x ∂P) -
        σ ^ 2 * ((1 / 2 : ℝ) * ∫ x, laplacianVec φ x ∂P)| ≤
      (C * ∫ w, ‖w‖ ^ 3 ∂Q) * |σ| ^ 3 := by
    intro σ
    have hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ φ p.1)
        (P.prod Q) :=
      (hP.integrable_est a).comp_fst (ν := Q)
    have hlin_terms : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          taylorLin φ p.1 p.2) (P.prod Q) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          taylorLin φ p.1 p.2 ∂(P.prod Q)) = 0 := by
      have h := integral_finset_sum_measure (P.prod Q) Finset.univ
        (fun (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          gradient φ p.1 i * p.2 i)
        (fun i _ ↦ (hP.integrable_grad a i).mul_prod (hQ.integrable_coord i))
      refine ⟨h.1, ?_⟩
      change ∫ p, ∑ i : Fin d, gradient φ p.1 i * p.2 i ∂(P.prod Q) = 0
      rw [← h.2]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hprod := MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
        (fun x ↦ gradient φ x i) (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
      rw [hprod, hQ.mean_zero i, mul_zero]
    have hquad_terms : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          taylorQuad φ p.1 p.2) (P.prod Q) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          taylorQuad φ p.1 p.2 ∂(P.prod Q)) = ∫ x, laplacianVec φ x ∂P := by
      have h_inner (i : Fin d) :
          Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ∑ j : Fin d, hessianEntry φ p.1 i j * p.2 i * p.2 j) (P.prod Q) ∧
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ∑ j : Fin d, hessianEntry φ p.1 i j * p.2 i * p.2 j ∂(P.prod Q)) =
            ∫ x, hessianEntry φ x i i ∂P := by
        have hj := integral_finset_sum_measure (P.prod Q) Finset.univ
          (fun (j : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            hessianEntry φ p.1 i j * (p.2 i * p.2 j))
          (fun j _ ↦ (hP.integrable_hess a i j).mul_prod (hQ.integrable_coord_mul i j))
        refine ⟨by simpa [mul_assoc] using hj.1, ?_⟩
        have hsum_j :
            (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ∑ j : Fin d, hessianEntry φ p.1 i j * p.2 i * p.2 j ∂(P.prod Q)) =
            ∑ j : Fin d,
              (∫ x, hessianEntry φ x i j ∂P) * (∫ w, w i * w j ∂Q) := by
          simp_rw [mul_assoc]
          rw [← hj.2]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
            (fun x ↦ hessianEntry φ x i j) (fun w : EuclideanSpace ℝ (Fin d) ↦ w i * w j)
        rw [hsum_j]
        simp_rw [hQ.cov_identity, mul_ite, mul_one, mul_zero]
        simp
      have hi := integral_finset_sum_measure (P.prod Q) Finset.univ
        (fun (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          ∑ j : Fin d, hessianEntry φ p.1 i j * p.2 i * p.2 j)
        (fun i _ ↦ (h_inner i).1)
      have hlap := integral_finset_sum_measure P Finset.univ
        (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦ hessianEntry φ x i i)
        (fun i _ ↦ hP.integrable_hess a i i)
      refine ⟨hi.1, ?_⟩
      change ∫ p, ∑ i : Fin d, ∑ j : Fin d, hessianEntry φ p.1 i j * p.2 i * p.2 j ∂(P.prod Q) = _
      rw [← hi.2]
      simp_rw [(h_inner _).2]
      exact hlap.2
    have hint_approx : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ taylorApprox φ σ p.1 p.2)
        (P.prod Q) :=
      (hint0.add (hlin_terms.1.const_mul σ)).add (hquad_terms.1.const_mul ((1 / 2 : ℝ) * σ ^ 2))
    have hint_val :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          taylorApprox φ σ p.1 p.2 ∂(P.prod Q)) =
        (∫ x, φ x ∂P) + σ ^ 2 * ((1 / 2 : ℝ) * ∫ x, laplacianVec φ x ∂P) := by
      have h1 :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (φ p.1 + σ * taylorLin φ p.1 p.2) + (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φ p.1 p.2
            ∂(P.prod Q)) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φ p.1 + σ * taylorLin φ p.1 p.2 ∂(P.prod Q)) +
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φ p.1 p.2 ∂(P.prod Q) :=
        integral_add (hint0.add (hlin_terms.1.const_mul σ))
          (hquad_terms.1.const_mul ((1 / 2 : ℝ) * σ ^ 2))
      have h2 :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φ p.1 + σ * taylorLin φ p.1 p.2 ∂(P.prod Q)) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), φ p.1 ∂(P.prod Q)) +
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            σ * taylorLin φ p.1 p.2 ∂(P.prod Q) :=
        integral_add hint0 (hlin_terms.1.const_mul σ)
      have hfst :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), φ p.1 ∂(P.prod Q)) =
          ∫ x, φ x ∂P := by
        have h0 := MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
          φ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        simpa using h0
      change ∫ p, (φ p.1 + σ * taylorLin φ p.1 p.2) +
        (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φ p.1 p.2 ∂(P.prod Q) = _
      rw [h1, h2, integral_const_mul, integral_const_mul,
        hfst, hlin_terms.2, hquad_terms.2]
      ring
    have hsub_eq :
        (∫ p, φ (p.1 + σ • p.2) ∂(P.prod Q)) - (∫ x, φ x ∂P) -
          σ ^ 2 * ((1 / 2 : ℝ) * ∫ x, laplacianVec φ x ∂P) =
        ∫ p, (φ (p.1 + σ • p.2) - taylorApprox φ σ p.1 p.2) ∂(P.prod Q) := by
      rw [integral_sub (h_int_noisy a σ) hint_approx, hint_val]
      ring
    rw [hsub_eq]
    have hsnd :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 3 ∂(P.prod Q)) =
        ∫ w, ‖w‖ ^ 3 ∂Q := by
      have h0 := MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 3)
      simpa using h0
    have hrhs :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (C * |σ| ^ 3) * ‖p.2‖ ^ 3 ∂(P.prod Q)) =
        (C * ∫ w, ‖w‖ ^ 3 ∂Q) * |σ| ^ 3 := by
      rw [integral_const_mul, hsnd]
      ring
    rw [← hrhs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun p ↦ norm_nonneg (φ (p.1 + σ • p.2) - taylorApprox φ σ p.1 p.2))
      ((hQ3.comp_snd (μ := P)).const_mul (C * |σ| ^ 3))
      (ae_of_all _ fun p ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_sub_taylorApprox_le ⟨C, hC0, hTay⟩ σ p.1 p.2
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K : ℝ := C * ∫ w, ‖w‖ ^ 3 ∂Q
  have hK0 : 0 ≤ K := mul_nonneg hC0 (integral_nonneg fun w ↦ pow_nonneg (norm_nonneg w) 3)
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun {σ} hσ0 hσd ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hσ0
  rw [Real.dist_eq, sub_zero] at hσd
  rw [Real.dist_eq, div_sub' (pow_ne_zero 2 hσ0), abs_div, abs_pow, sq_abs]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
  calc
    _ ≤ (K * |σ| ^ 3) / σ ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ hσ2.le
        simpa [φ, mul_comm] using hbound σ
    _ = K * |σ| := by
        rw [← sq_abs σ]
        have hne : |σ| ≠ 0 := abs_ne_zero.mpr hσ0
        field_simp
    _ < (K + 1) * (ε / (K + 1)) := by
        nlinarith [abs_nonneg σ]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Second-order noisy product moment expansion (`IGWS_v3.tex:866-867`):
`lim_{σ → 0} (E[θ̂_a(X + σ W) θ̂_b(X + σ W)] - E[θ̂_a(X) θ̂_b(X)]) / σ²` equals
`(1/2) E[θ̂_a Δθ̂_b + θ̂_b Δθ̂_a] + E[⟪∇θ̂_a, ∇θ̂_b⟫]`. -/
theorem tendsto_noisy_prod_sub_div_sq
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hP : HasRobustnessMoments P est) (hQ : IsIsotropicNoise Q)
    (h_int_prod : ∀ (a b : Fin m) (σ : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est (p.1 + σ • p.2) a * est (p.1 + σ • p.2) b) (P.prod Q))
    (a b : Fin m) :
    Tendsto (fun σ : ℝ ↦
        ((∫ p, est (p.1 + σ • p.2) a * est (p.1 + σ • p.2) b ∂(P.prod Q)) -
          ∫ x, est x a * est x b ∂P) / σ ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ x, (est x a * laplacianVec (fun y ↦ est y b) x +
          est x b * laplacianVec (fun y ↦ est y a) x) ∂P +
        ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x)
          (gradient (fun y ↦ est y b) x) ∂P)) := by
  let φa : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ est x a
  let φb : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ est x b
  obtain ⟨Ca, hCa0, hTaya⟩ := hP.taylor a
  obtain ⟨Cb, hCb0, hTayb⟩ := hP.taylor b
  have hQ3 := hQ.integrable_norm_pow (by decide : 3 ≤ 6)
  have hQ4 := hQ.integrable_norm_pow (by decide : 4 ≤ 6)
  have hQ5 := hQ.integrable_norm_pow (by decide : 5 ≤ 6)
  have hQ6 := hQ.integrable_norm_pow_six
  let quadCoeff : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    (1 / 2 : ℝ) * (φa p.1 * taylorQuad φb p.1 p.2 + φb p.1 * taylorQuad φa p.1 p.2) +
      taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2
  have hcross (u v : Fin m) :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est p.1 u * taylorQuad (fun y ↦ est y v) p.1 p.2) (P.prod Q) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        est p.1 u * taylorQuad (fun y ↦ est y v) p.1 p.2 ∂(P.prod Q)) =
        ∫ x, est x u * laplacianVec (fun y ↦ est y v) x ∂P := by
    have h_inner (i : Fin d) :
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin d, (est p.1 u * hessianEntry (fun y ↦ est y v) p.1 i j) *
            (p.2 i * p.2 j)) (P.prod Q) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∑ j : Fin d, (est p.1 u * hessianEntry (fun y ↦ est y v) p.1 i j) *
            (p.2 i * p.2 j) ∂(P.prod Q)) =
          ∫ x, est x u * hessianEntry (fun y ↦ est y v) x i i ∂P := by
      have hj := integral_finset_sum_measure (P.prod Q) Finset.univ
        (fun (j : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (est p.1 u * hessianEntry (fun y ↦ est y v) p.1 i j) * (p.2 i * p.2 j))
        (fun j _ ↦ (hP.integrable_est_mul_hess u v i j).mul_prod (hQ.integrable_coord_mul i j))
      refine ⟨hj.1, ?_⟩
      rw [← hj.2]
      have hprod_j : ∀ j : Fin d,
          (∫ x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (est x.1 u * hessianEntry (fun y ↦ est y v) x.1 i j) * (x.2 i * x.2 j) ∂(P.prod Q)) =
          (∫ x, est x u * hessianEntry (fun y ↦ est y v) x i j ∂P) *
            (∫ w, w i * w j ∂Q) := fun j ↦
        MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
          (fun x ↦ est x u * hessianEntry (fun y ↦ est y v) x i j)
          (fun w ↦ w i * w j)
      simp_rw [hprod_j, hQ.cov_identity, mul_ite, mul_one, mul_zero]
      simp
    have hi := integral_finset_sum_measure (P.prod Q) Finset.univ
      (fun (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∑ j : Fin d, (est p.1 u * hessianEntry (fun y ↦ est y v) p.1 i j) * (p.2 i * p.2 j))
      (fun i _ ↦ (h_inner i).1)
    have hlap := integral_finset_sum_measure P Finset.univ
      (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
        est x u * hessianEntry (fun y ↦ est y v) x i i)
      (fun i _ ↦ hP.integrable_est_mul_hess u v i i)
    have hrew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est p.1 u * taylorQuad (fun y ↦ est y v) p.1 p.2) =
        fun p ↦ ∑ i : Fin d, ∑ j : Fin d,
          (est p.1 u * hessianEntry (fun y ↦ est y v) p.1 i j) * (p.2 i * p.2 j) := by
      ext p; simp [taylorQuad, Finset.mul_sum, mul_assoc]
    refine ⟨hrew ▸ hi.1, ?_⟩
    rw [hrew, ← hi.2]
    simp_rw [(h_inner _).2]
    rw [hlap.2]
    congr 1; ext x; simp [laplacianVec_eq_sum_hessianEntry_diag, Finset.mul_sum]
  have hgrad :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2) (P.prod Q) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2 ∂(P.prod Q)) =
        ∫ x, inner (𝕜 := ℝ) (gradient φa x) (gradient φb x) ∂P := by
    have h_inner (i : Fin d) :
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin d, (gradient φa p.1 i * gradient φb p.1 j) * (p.2 i * p.2 j)) (P.prod Q) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∑ j : Fin d, (gradient φa p.1 i * gradient φb p.1 j) * (p.2 i * p.2 j) ∂(P.prod Q)) =
          ∫ x, gradient φa x i * gradient φb x i ∂P := by
      have hj := integral_finset_sum_measure (P.prod Q) Finset.univ
        (fun (j : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (gradient φa p.1 i * gradient φb p.1 j) * (p.2 i * p.2 j))
        (fun j _ ↦ (hP.integrable_grad_mul_grad a b i j).mul_prod (hQ.integrable_coord_mul i j))
      refine ⟨hj.1, ?_⟩
      rw [← hj.2]
      have hprod_j : ∀ j : Fin d,
          (∫ x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (gradient φa x.1 i * gradient φb x.1 j) * (x.2 i * x.2 j) ∂(P.prod Q)) =
          (∫ x, gradient φa x i * gradient φb x j ∂P) * (∫ w, w i * w j ∂Q) := fun j ↦
        MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
          (fun x ↦ gradient φa x i * gradient φb x j)
          (fun w ↦ w i * w j)
      simp_rw [hprod_j, hQ.cov_identity, mul_ite, mul_one, mul_zero]
      simp
    have hi := integral_finset_sum_measure (P.prod Q) Finset.univ
      (fun (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∑ j : Fin d, (gradient φa p.1 i * gradient φb p.1 j) * (p.2 i * p.2 j))
      (fun i _ ↦ (h_inner i).1)
    have hsum_i := integral_finset_sum_measure P Finset.univ
      (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦ gradient φa x i * gradient φb x i)
      (fun i _ ↦ hP.integrable_grad_mul_grad a b i i)
    have hrew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2) =
        fun p ↦ ∑ i : Fin d, ∑ j : Fin d,
          (gradient φa p.1 i * gradient φb p.1 j) * (p.2 i * p.2 j) := by
      ext p
      simp only [taylorLin, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    refine ⟨hrew ▸ hi.1, ?_⟩
    rw [hrew, ← hi.2]
    simp_rw [(h_inner _).2]
    rw [hsum_i.2]
    congr 1; ext x; rw [inner_eq_sum_coords]
  have hlin_cross (u v : Fin m) :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est p.1 u * taylorLin (fun y ↦ est y v) p.1 p.2) (P.prod Q) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        est p.1 u * taylorLin (fun y ↦ est y v) p.1 p.2 ∂(P.prod Q)) = 0 := by
    have hi := integral_finset_sum_measure (P.prod Q) Finset.univ
      (fun (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (est p.1 u * gradient (fun y ↦ est y v) p.1 i) * p.2 i)
      (fun i _ ↦ (hP.integrable_est_mul_grad u v i).mul_prod (hQ.integrable_coord i))
    have hrew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est p.1 u * taylorLin (fun y ↦ est y v) p.1 p.2) =
        fun p ↦ ∑ i : Fin d, (est p.1 u * gradient (fun y ↦ est y v) p.1 i) * p.2 i := by
      ext p; simp [taylorLin, Finset.mul_sum, mul_assoc]
    refine ⟨hrew ▸ hi.1, ?_⟩
    rw [hrew, ← hi.2]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hprod_i := MeasureTheory.integral_prod_mul (μ := P) (ν := Q)
      (fun x ↦ est x u * gradient (fun y ↦ est y v) x i)
      (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
    rw [hprod_i, hQ.mean_zero i, mul_zero]
  have hab := hcross a b
  have hba := hcross b a
  have hlap_ab := integral_finset_sum_measure P Finset.univ
    (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
      est x a * hessianEntry (fun y ↦ est y b) x i i)
    (fun i _ ↦ hP.integrable_est_mul_hess a b i i)
  have hlap_ba := integral_finset_sum_measure P Finset.univ
    (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
      est x b * hessianEntry (fun y ↦ est y a) x i i)
    (fun i _ ↦ hP.integrable_est_mul_hess b a i i)
  have hlap_sum :
      (∫ x, φa x * laplacianVec φb x ∂P) + (∫ x, φb x * laplacianVec φa x ∂P) =
      ∫ x, (φa x * laplacianVec φb x + φb x * laplacianVec φa x) ∂P := by
    have ha_eq : (fun x ↦ φa x * laplacianVec φb x) =
        fun x ↦ ∑ i : Fin d, est x a * hessianEntry (fun y ↦ est y b) x i i := by
      ext x; simp [φa, φb, laplacianVec_eq_sum_hessianEntry_diag, Finset.mul_sum]
    have hb_eq : (fun x ↦ φb x * laplacianVec φa x) =
        fun x ↦ ∑ i : Fin d, est x b * hessianEntry (fun y ↦ est y a) x i i := by
      ext x; simp [φa, φb, laplacianVec_eq_sum_hessianEntry_diag, Finset.mul_sum]
    rw [ha_eq, hb_eq, ← integral_add hlap_ab.1 hlap_ba.1]
    congr 1; ext x; simp [φa, φb, laplacianVec_eq_sum_hessianEntry_diag, Finset.mul_sum]
  have hquad_int : Integrable quadCoeff (P.prod Q) ∧
      (∫ p, quadCoeff p ∂(P.prod Q)) =
      (1 / 2 : ℝ) * ∫ x, (φa x * laplacianVec φb x + φb x * laplacianVec φa x) ∂P +
        ∫ x, inner (𝕜 := ℝ) (gradient φa x) (gradient φb x) ∂P := by
    refine ⟨((hab.1.add hba.1).const_mul (1 / 2 : ℝ)).add hgrad.1, ?_⟩
    have hq_eq :
        (∫ p, ((1 / 2 : ℝ) * (φa p.1 * taylorQuad φb p.1 p.2 + φb p.1 * taylorQuad φa p.1 p.2)) +
          taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2 ∂(P.prod Q)) =
        (∫ p, (1 / 2 : ℝ) * (φa p.1 * taylorQuad φb p.1 p.2 + φb p.1 * taylorQuad φa p.1 p.2)
          ∂(P.prod Q)) +
        ∫ p, taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2 ∂(P.prod Q) :=
      integral_add ((hab.1.add hba.1).const_mul (1 / 2 : ℝ)) hgrad.1
    change ∫ p, ((1 / 2 : ℝ) * (φa p.1 * taylorQuad φb p.1 p.2 + φb p.1 * taylorQuad φa p.1 p.2)) +
      taylorLin φa p.1 p.2 * taylorLin φb p.1 p.2 ∂(P.prod Q) = _
    rw [hq_eq, integral_const_mul, integral_add hab.1 hba.1, hab.2, hba.2, hgrad.2, hlap_sum]
  let Ga : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin d, |gradient φa x i|
  let Gb : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin d, |gradient φb x i|
  let Ha : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ i : Fin d, ∑ j : Fin d, |hessianEntry φa x i j|
  let Hb : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ i : Fin d, ∑ j : Fin d, |hessianEntry φb x i j|
  let Mx : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (1 / 2 : ℝ) * (Ga x * Hb x + Ha x * Gb x) + (1 / 4 : ℝ) * (Ha x * Hb x) +
      (|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * Cb +
      Ca * (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x) + Ca * Cb
  let Wenv : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    ‖w‖ ^ 3 + ‖w‖ ^ 4 + ‖w‖ ^ 5 + ‖w‖ ^ 6
  have hWenv_int : Integrable Wenv Q := ((hQ3.add hQ4).add hQ5).add hQ6
  have hWenv_nonneg : ∀ w, 0 ≤ Wenv w := fun w ↦ by dsimp [Wenv]; positivity
  have hMx_int : Integrable Mx P := by
    have hGaHb : Integrable (fun x ↦ Ga x * Hb x) P := by
      have h1 := integral_finset_sum_measure P Finset.univ
        (fun j x ↦ ∑ k : Fin d, ∑ i : Fin d,
          |gradient φa x i| * |hessianEntry φb x j k|)
        (fun j _ ↦ (integral_finset_sum_measure P Finset.univ
          (fun k x ↦ ∑ i : Fin d, |gradient φa x i| * |hessianEntry φb x j k|)
          (fun k _ ↦ (integral_finset_sum_measure P Finset.univ
            (fun i x ↦ |gradient φa x i| * |hessianEntry φb x j k|)
            (fun i _ ↦ hP.integrable_grad_mul_hess a b i j k)).1)).1)
      convert h1.1 using 1; ext x; simp [Ga, Hb, Finset.sum_mul, Finset.mul_sum]
    have hHaGb : Integrable (fun x ↦ Ha x * Gb x) P := by
      have h1 := integral_finset_sum_measure P Finset.univ
        (fun k x ↦ ∑ i : Fin d, ∑ j : Fin d,
          |gradient φb x k| * |hessianEntry φa x i j|)
        (fun k _ ↦ (integral_finset_sum_measure P Finset.univ
          (fun i x ↦ ∑ j : Fin d, |gradient φb x k| * |hessianEntry φa x i j|)
          (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
            (fun j x ↦ |gradient φb x k| * |hessianEntry φa x i j|)
            (fun j _ ↦ hP.integrable_grad_mul_hess b a k i j)).1)).1)
      convert h1.1 using 1; ext x; simp [Ha, Gb, Finset.mul_sum, mul_comm]
    have hHaHb : Integrable (fun x ↦ Ha x * Hb x) P := by
      have h1 := integral_finset_sum_measure P Finset.univ
        (fun k x ↦ ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |hessianEntry φa x i j| * |hessianEntry φb x k l|)
        (fun k _ ↦ (integral_finset_sum_measure P Finset.univ
          (fun l x ↦ ∑ i : Fin d, ∑ j : Fin d,
            |hessianEntry φa x i j| * |hessianEntry φb x k l|)
          (fun l _ ↦ (integral_finset_sum_measure P Finset.univ
            (fun i x ↦ ∑ j : Fin d, |hessianEntry φa x i j| * |hessianEntry φb x k l|)
            (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
              (fun j x ↦ |hessianEntry φa x i j| * |hessianEntry φb x k l|)
              (fun j _ ↦ hP.integrable_hess_mul_hess a b i j k l)).1)).1)).1)
      convert h1.1 using 1; ext x; simp [Ha, Hb, Finset.sum_mul, Finset.mul_sum]
    have hGa_int : Integrable Ga P :=
      (integral_finset_sum_measure P Finset.univ
        (fun i x ↦ |gradient φa x i|) (fun i _ ↦ hP.integrable_abs_grad a i)).1
    have hGb_int : Integrable Gb P :=
      (integral_finset_sum_measure P Finset.univ
        (fun i x ↦ |gradient φb x i|) (fun i _ ↦ hP.integrable_abs_grad b i)).1
    have hHa_int : Integrable Ha P :=
      (integral_finset_sum_measure P Finset.univ
        (fun i x ↦ ∑ j : Fin d, |hessianEntry φa x i j|)
        (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
          (fun j x ↦ |hessianEntry φa x i j|)
          (fun j _ ↦ hP.integrable_abs_hess a i j)).1)).1
    have hHb_int : Integrable Hb P :=
      (integral_finset_sum_measure P Finset.univ
        (fun i x ↦ ∑ j : Fin d, |hessianEntry φb x i j|)
        (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
          (fun j x ↦ |hessianEntry φb x i j|)
          (fun j _ ↦ hP.integrable_abs_hess b i j)).1)).1
    have h1 := ((hGaHb.add hHaGb).const_mul (1 / 2 : ℝ)).add (hHaHb.const_mul (1 / 4 : ℝ))
    have h2 := (((hP.integrable_abs_est a).add hGa_int).add
      (hHa_int.const_mul (1 / 2 : ℝ))).mul_const Cb
    have h3 := (((hP.integrable_abs_est b).add hGb_int).add
      (hHb_int.const_mul (1 / 2 : ℝ))).const_mul Ca
    exact ((h1.add h2).add h3).add (integrable_const (Ca * Cb))
  have hMx_nonneg : ∀ x, 0 ≤ Mx x := fun x ↦ by
    have hGa0 : 0 ≤ Ga x := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hGb0 : 0 ≤ Gb x := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hHa0 : 0 ≤ Ha x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hHb0 : 0 ≤ Hb x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    dsimp [Mx]; positivity
  set K : ℝ := (∫ x, Mx x ∂P) * (∫ w, Wenv w ∂Q)
  have hK0 : 0 ≤ K := mul_nonneg (integral_nonneg hMx_nonneg) (integral_nonneg hWenv_nonneg)
  have hbound : ∀ σ : ℝ, |σ| ≤ 1 →
      |(∫ p, φa (p.1 + σ • p.2) * φb (p.1 + σ • p.2) ∂(P.prod Q)) - (∫ x, φa x * φb x ∂P) -
        σ ^ 2 * ((1 / 2 : ℝ) * ∫ x, (φa x * laplacianVec φb x + φb x * laplacianVec φa x) ∂P +
          ∫ x, inner (𝕜 := ℝ) (gradient φa x) (gradient φb x) ∂P)| ≤
      K * |σ| ^ 3 := by
    intro σ hσ1
    let mainApprox : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      φa p.1 * φb p.1 +
        σ * (φa p.1 * taylorLin φb p.1 p.2 + φb p.1 * taylorLin φa p.1 p.2) +
        σ ^ 2 * quadCoeff p
    have hint_base : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ φa p.1 * φb p.1)
        (P.prod Q) :=
      (hP.integrable_est_mul a b).comp_fst (ν := Q)
    have hint_main : Integrable mainApprox (P.prod Q) :=
      (hint_base.add (((hlin_cross a b).1.add (hlin_cross b a).1).const_mul σ)).add
        (hquad_int.1.const_mul (σ ^ 2))
    have hval_main :
        (∫ p, mainApprox p ∂(P.prod Q)) =
        (∫ x, φa x * φb x ∂P) +
          σ ^ 2 * ((1 / 2 : ℝ) * ∫ x, (φa x * laplacianVec φb x + φb x * laplacianVec φa x) ∂P +
            ∫ x, inner (𝕜 := ℝ) (gradient φa x) (gradient φb x) ∂P) := by
      have hm1 :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (φa p.1 * φb p.1 +
              σ * (φa p.1 * taylorLin φb p.1 p.2 + φb p.1 * taylorLin φa p.1 p.2)) +
            σ ^ 2 * quadCoeff p ∂(P.prod Q)) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φa p.1 * φb p.1 +
              σ * (φa p.1 * taylorLin φb p.1 p.2 + φb p.1 * taylorLin φa p.1 p.2)
            ∂(P.prod Q)) +
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            σ ^ 2 * quadCoeff p ∂(P.prod Q) :=
        integral_add (hint_base.add (((hlin_cross a b).1.add (hlin_cross b a).1).const_mul σ))
          (hquad_int.1.const_mul (σ ^ 2))
      have hm2 :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φa p.1 * φb p.1 +
              σ * (φa p.1 * taylorLin φb p.1 p.2 + φb p.1 * taylorLin φa p.1 p.2)
            ∂(P.prod Q)) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φa p.1 * φb p.1 ∂(P.prod Q)) +
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            σ * (φa p.1 * taylorLin φb p.1 p.2 + φb p.1 * taylorLin φa p.1 p.2)
            ∂(P.prod Q) :=
        integral_add hint_base (((hlin_cross a b).1.add (hlin_cross b a).1).const_mul σ)
      have hfst0 := MeasureTheory.integral_prod_mul
        (μ := P) (ν := Q)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ φa x * φb x)
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      have hfst :
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φa p.1 * φb p.1 ∂(P.prod Q)) = ∫ x, φa x * φb x ∂P := by
        simpa using hfst0
      change ∫ p, (φa p.1 * φb p.1 +
        σ * (φa p.1 * taylorLin φb p.1 p.2 + φb p.1 * taylorLin φa p.1 p.2)) +
        σ ^ 2 * quadCoeff p ∂(P.prod Q) = _
      rw [hm1, hm2, integral_const_mul, integral_const_mul,
        integral_add (hlin_cross a b).1 (hlin_cross b a).1,
        (hlin_cross a b).2, (hlin_cross b a).2,
        hfst, hquad_int.2]
      ring
    have hsub_eq :
        (∫ p, φa (p.1 + σ • p.2) * φb (p.1 + σ • p.2) ∂(P.prod Q)) - (∫ x, φa x * φb x ∂P) -
          σ ^ 2 * ((1 / 2 : ℝ) * ∫ x, (φa x * laplacianVec φb x + φb x * laplacianVec φa x) ∂P +
            ∫ x, inner (𝕜 := ℝ) (gradient φa x) (gradient φb x) ∂P) =
        ∫ p, (φa (p.1 + σ • p.2) * φb (p.1 + σ • p.2) - mainApprox p) ∂(P.prod Q) := by
      rw [integral_sub (h_int_prod a b σ) hint_main, hval_main]
      ring
    rw [hsub_eq]
    have hrhs :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          |σ| ^ 3 * (Mx p.1 * Wenv p.2) ∂(P.prod Q)) = K * |σ| ^ 3 := by
      rw [integral_const_mul, MeasureTheory.integral_prod_mul]
      dsimp [K]; ring
    rw [← hrhs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun p ↦ norm_nonneg (φa (p.1 + σ • p.2) * φb (p.1 + σ • p.2) - mainApprox p))
      ((hMx_int.mul_prod hWenv_int).const_mul (|σ| ^ 3))
      (ae_of_all _ fun p ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs]
    set x := p.1
    set w := p.2
    set Aa := taylorApprox φa σ x w
    set Ab := taylorApprox φb σ x w
    set Ra := φa (x + σ • w) - Aa
    set Rb := φb (x + σ • w) - Ab
    have hRa : |Ra| ≤ Ca * |σ| ^ 3 * ‖w‖ ^ 3 := abs_sub_taylorApprox_le ⟨Ca, hCa0, hTaya⟩ σ x w
    have hRb : |Rb| ≤ Cb * |σ| ^ 3 * ‖w‖ ^ 3 := abs_sub_taylorApprox_le ⟨Cb, hCb0, hTayb⟩ σ x w
    have hAa_le : |Aa| ≤ (|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * (1 + ‖w‖ + ‖w‖ ^ 2) := by
      have h1 : |Aa| ≤ |φa x| + |σ| * |taylorLin φa x w| +
          (1 / 2 : ℝ) * σ ^ 2 * |taylorQuad φa x w| := by
        dsimp [Aa, taylorApprox]
        calc
          |φa x + σ * taylorLin φa x w + (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φa x w|
            ≤ |φa x + σ * taylorLin φa x w| + |(1 / 2 : ℝ) * σ ^ 2 * taylorQuad φa x w| :=
              abs_add_le _ _
          _ ≤ |φa x| + |σ * taylorLin φa x w| + |(1 / 2 : ℝ) * σ ^ 2 * taylorQuad φa x w| := by
              gcongr; exact abs_add_le _ _
          _ = |φa x| + |σ| * |taylorLin φa x w| + (1 / 2 : ℝ) * σ ^ 2 * |taylorQuad φa x w| := by
              simp [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
      have hL : |taylorLin φa x w| ≤ Ga x * ‖w‖ := abs_taylorLin_le φa x w
      have hQ_le : |taylorQuad φa x w| ≤ Ha x * ‖w‖ ^ 2 := abs_taylorQuad_le φa x w
      have hw0 := norm_nonneg w
      have hGa0 : 0 ≤ Ga x := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      have hHa0 : 0 ≤ Ha x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      calc
        |Aa| ≤ |φa x| + |σ| * |taylorLin φa x w| +
            (1 / 2 : ℝ) * σ ^ 2 * |taylorQuad φa x w| := h1
        _ ≤ |φa x| + 1 * (Ga x * ‖w‖) + (1 / 2 : ℝ) * 1 * (Ha x * ‖w‖ ^ 2) := by
            gcongr
        _ ≤ (|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * (1 + ‖w‖ + ‖w‖ ^ 2) := by
            have hrem : 0 ≤ |φa x| * (‖w‖ + ‖w‖ ^ 2) + Ga x * (1 + ‖w‖ ^ 2) +
                (1 / 2 : ℝ) * Ha x * (1 + ‖w‖) := by positivity
            linarith
    have hAb_le : |Ab| ≤ (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x) * (1 + ‖w‖ + ‖w‖ ^ 2) := by
      have h1 : |Ab| ≤ |φb x| + |σ| * |taylorLin φb x w| +
          (1 / 2 : ℝ) * σ ^ 2 * |taylorQuad φb x w| := by
        dsimp [Ab, taylorApprox]
        calc
          |φb x + σ * taylorLin φb x w + (1 / 2 : ℝ) * σ ^ 2 * taylorQuad φb x w|
            ≤ |φb x + σ * taylorLin φb x w| + |(1 / 2 : ℝ) * σ ^ 2 * taylorQuad φb x w| :=
              abs_add_le _ _
          _ ≤ |φb x| + |σ * taylorLin φb x w| + |(1 / 2 : ℝ) * σ ^ 2 * taylorQuad φb x w| := by
              gcongr; exact abs_add_le _ _
          _ = |φb x| + |σ| * |taylorLin φb x w| + (1 / 2 : ℝ) * σ ^ 2 * |taylorQuad φb x w| := by
              simp [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
      have hL : |taylorLin φb x w| ≤ Gb x * ‖w‖ := abs_taylorLin_le φb x w
      have hQ_le : |taylorQuad φb x w| ≤ Hb x * ‖w‖ ^ 2 := abs_taylorQuad_le φb x w
      have hw0 := norm_nonneg w
      have hGb0 : 0 ≤ Gb x := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      have hHb0 : 0 ≤ Hb x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      calc
        |Ab| ≤ |φb x| + |σ| * |taylorLin φb x w| +
            (1 / 2 : ℝ) * σ ^ 2 * |taylorQuad φb x w| := h1
        _ ≤ |φb x| + 1 * (Gb x * ‖w‖) + (1 / 2 : ℝ) * 1 * (Hb x * ‖w‖ ^ 2) := by
            gcongr
        _ ≤ (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x) * (1 + ‖w‖ + ‖w‖ ^ 2) := by
            have hrem : 0 ≤ |φb x| * (‖w‖ + ‖w‖ ^ 2) + Gb x * (1 + ‖w‖ ^ 2) +
                (1 / 2 : ℝ) * Hb x * (1 + ‖w‖) := by positivity
            linarith
    have hsplit : φa (x + σ • w) * φb (x + σ • w) - mainApprox p =
        σ ^ 3 * ((1 / 2 : ℝ) * (taylorLin φa x w * taylorQuad φb x w +
          taylorQuad φa x w * taylorLin φb x w) +
          (1 / 4 : ℝ) * σ * (taylorQuad φa x w * taylorQuad φb x w)) +
        Aa * Rb + Ra * Ab + Ra * Rb := by
      have hfa : φa (x + σ • w) = Aa + Ra := by simp [Ra]
      have hfb : φb (x + σ • w) = Ab + Rb := by simp [Rb]
      rw [hfa, hfb]
      dsimp [Aa, Ab, mainApprox, quadCoeff, taylorApprox]
      ring
    rw [hsplit]
    have hw0 := norm_nonneg w
    have hσ0 := abs_nonneg σ
    have hσ4 : |σ| ^ 4 ≤ |σ| ^ 3 := by
      calc
        |σ| ^ 4 = |σ| ^ 3 * |σ| := by ring
        _ ≤ |σ| ^ 3 * 1 := mul_le_mul_of_nonneg_left hσ1 (pow_nonneg hσ0 3)
        _ = |σ| ^ 3 := mul_one _
    have hσ6 : |σ| ^ 6 ≤ |σ| ^ 3 := by
      have h1 : |σ| ^ 3 ≤ 1 := pow_le_one₀ hσ0 hσ1
      calc
        |σ| ^ 6 = |σ| ^ 3 * |σ| ^ 3 := by ring
        _ ≤ |σ| ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hσ0 3)
        _ = |σ| ^ 3 := mul_one _
    have hw_poly : (1 + ‖w‖ + ‖w‖ ^ 2) * ‖w‖ ^ 3 ≤ Wenv w := by
      have hexp : (1 + ‖w‖ + ‖w‖ ^ 2) * ‖w‖ ^ 3 + ‖w‖ ^ 6 = Wenv w := by
        dsimp [Wenv]; ring
      rw [← hexp]
      exact le_add_of_nonneg_right (pow_nonneg hw0 6)
    have hLa : |taylorLin φa x w| ≤ Ga x * ‖w‖ := abs_taylorLin_le φa x w
    have hLb : |taylorLin φb x w| ≤ Gb x * ‖w‖ := abs_taylorLin_le φb x w
    have hQa : |taylorQuad φa x w| ≤ Ha x * ‖w‖ ^ 2 := abs_taylorQuad_le φa x w
    have hQb : |taylorQuad φb x w| ≤ Hb x * ‖w‖ ^ 2 := abs_taylorQuad_le φb x w
    have hGa0 : 0 ≤ Ga x := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hGb0 : 0 ≤ Gb x := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hHa0 : 0 ≤ Ha x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hHb0 : 0 ≤ Hb x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have ht1 :
        |σ ^ 3 * ((1 / 2 : ℝ) * (taylorLin φa x w * taylorQuad φb x w +
          taylorQuad φa x w * taylorLin φb x w) +
          (1 / 4 : ℝ) * σ * (taylorQuad φa x w * taylorQuad φb x w))| ≤
        |σ| ^ 3 * (((1 / 2 : ℝ) * (Ga x * Hb x + Ha x * Gb x) +
          (1 / 4 : ℝ) * (Ha x * Hb x)) * Wenv w) := by
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hσ0 3)
      have habs1 : |(1 / 2 : ℝ) * (taylorLin φa x w * taylorQuad φb x w +
          taylorQuad φa x w * taylorLin φb x w) +
          (1 / 4 : ℝ) * σ * (taylorQuad φa x w * taylorQuad φb x w)| ≤
          (1 / 2 : ℝ) * (|taylorLin φa x w| * |taylorQuad φb x w| +
            |taylorQuad φa x w| * |taylorLin φb x w|) +
          (1 / 4 : ℝ) * |σ| * (|taylorQuad φa x w| * |taylorQuad φb x w|) := by
        calc
          |(1 / 2 : ℝ) * (taylorLin φa x w * taylorQuad φb x w +
              taylorQuad φa x w * taylorLin φb x w) +
              (1 / 4 : ℝ) * σ * (taylorQuad φa x w * taylorQuad φb x w)|
            ≤ |(1 / 2 : ℝ) * (taylorLin φa x w * taylorQuad φb x w +
                taylorQuad φa x w * taylorLin φb x w)| +
              |(1 / 4 : ℝ) * σ * (taylorQuad φa x w * taylorQuad φb x w)| := abs_add_le _ _
          _ ≤ (1 / 2 : ℝ) * (|taylorLin φa x w * taylorQuad φb x w| +
                |taylorQuad φa x w * taylorLin φb x w|) +
              (1 / 4 : ℝ) * |σ| * |taylorQuad φa x w * taylorQuad φb x w| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              gcongr; exact abs_add_le _ _
          _ = (1 / 2 : ℝ) * (|taylorLin φa x w| * |taylorQuad φb x w| +
                |taylorQuad φa x w| * |taylorLin φb x w|) +
              (1 / 4 : ℝ) * |σ| * (|taylorQuad φa x w| * |taylorQuad φb x w|) := by
              simp [abs_mul]
      have hLQ1 : |taylorLin φa x w| * |taylorQuad φb x w| ≤ (Ga x * Hb x) * ‖w‖ ^ 3 := by
        calc
          |taylorLin φa x w| * |taylorQuad φb x w|
            ≤ (Ga x * ‖w‖) * (Hb x * ‖w‖ ^ 2) :=
              mul_le_mul hLa hQb (abs_nonneg _) (mul_nonneg hGa0 hw0)
          _ = (Ga x * Hb x) * ‖w‖ ^ 3 := by ring
      have hLQ2 : |taylorQuad φa x w| * |taylorLin φb x w| ≤ (Ha x * Gb x) * ‖w‖ ^ 3 := by
        calc
          |taylorQuad φa x w| * |taylorLin φb x w|
            ≤ (Ha x * ‖w‖ ^ 2) * (Gb x * ‖w‖) :=
              mul_le_mul hQa hLb (abs_nonneg _) (mul_nonneg hHa0 (sq_nonneg ‖w‖))
          _ = (Ha x * Gb x) * ‖w‖ ^ 3 := by ring
      have hQQ : |σ| * (|taylorQuad φa x w| * |taylorQuad φb x w|) ≤ (Ha x * Hb x) * ‖w‖ ^ 4 := by
        have hQQ0 : |taylorQuad φa x w| * |taylorQuad φb x w| ≤ (Ha x * Hb x) * ‖w‖ ^ 4 := by
          calc
            |taylorQuad φa x w| * |taylorQuad φb x w|
              ≤ (Ha x * ‖w‖ ^ 2) * (Hb x * ‖w‖ ^ 2) :=
                mul_le_mul hQa hQb (abs_nonneg _) (mul_nonneg hHa0 (sq_nonneg ‖w‖))
            _ = (Ha x * Hb x) * ‖w‖ ^ 4 := by ring
        calc
          |σ| * (|taylorQuad φa x w| * |taylorQuad φb x w|)
            ≤ 1 * ((Ha x * Hb x) * ‖w‖ ^ 4) :=
              mul_le_mul hσ1 hQQ0 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = (Ha x * Hb x) * ‖w‖ ^ 4 := one_mul _
      have hw3_le : ‖w‖ ^ 3 ≤ Wenv w := by
        have hexp : ‖w‖ ^ 3 + (‖w‖ ^ 4 + ‖w‖ ^ 5 + ‖w‖ ^ 6) = Wenv w := by dsimp [Wenv]; ring
        rw [← hexp]
        exact le_add_of_nonneg_right
          (add_nonneg (add_nonneg (pow_nonneg hw0 4) (pow_nonneg hw0 5)) (pow_nonneg hw0 6))
      have hw4_le : ‖w‖ ^ 4 ≤ Wenv w := by
        have hexp : ‖w‖ ^ 4 + (‖w‖ ^ 3 + ‖w‖ ^ 5 + ‖w‖ ^ 6) = Wenv w := by dsimp [Wenv]; ring
        rw [← hexp]
        exact le_add_of_nonneg_right
          (add_nonneg (add_nonneg (pow_nonneg hw0 3) (pow_nonneg hw0 5)) (pow_nonneg hw0 6))
      have ht1_a : (Ga x * Hb x) * ‖w‖ ^ 3 ≤ (Ga x * Hb x) * Wenv w :=
        mul_le_mul_of_nonneg_left hw3_le (mul_nonneg hGa0 hHb0)
      have ht1_b : (Ha x * Gb x) * ‖w‖ ^ 3 ≤ (Ha x * Gb x) * Wenv w :=
        mul_le_mul_of_nonneg_left hw3_le (mul_nonneg hHa0 hGb0)
      have ht1_c : (Ha x * Hb x) * ‖w‖ ^ 4 ≤ (Ha x * Hb x) * Wenv w :=
        mul_le_mul_of_nonneg_left hw4_le (mul_nonneg hHa0 hHb0)
      calc
        |(1 / 2 : ℝ) * (taylorLin φa x w * taylorQuad φb x w +
            taylorQuad φa x w * taylorLin φb x w) +
            (1 / 4 : ℝ) * σ * (taylorQuad φa x w * taylorQuad φb x w)|
          ≤ (1 / 2 : ℝ) * ((Ga x * Hb x) * ‖w‖ ^ 3 + (Ha x * Gb x) * ‖w‖ ^ 3) +
              (1 / 4 : ℝ) * ((Ha x * Hb x) * ‖w‖ ^ 4) :=
            habs1.trans (add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hLQ1 hLQ2) (by norm_num : (0 : ℝ) ≤ 1 / 2))
              (by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hQQ (by norm_num : (0 : ℝ) ≤ 1 / 4)))
        _ ≤ (1 / 2 : ℝ) * ((Ga x * Hb x) * Wenv w + (Ha x * Gb x) * Wenv w) +
              (1 / 4 : ℝ) * ((Ha x * Hb x) * Wenv w) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add ht1_a ht1_b) (by norm_num : (0 : ℝ) ≤ 1 / 2))
              (mul_le_mul_of_nonneg_left ht1_c (by norm_num : (0 : ℝ) ≤ 1 / 4))
        _ = ((1 / 2 : ℝ) * (Ga x * Hb x + Ha x * Gb x) +
              (1 / 4 : ℝ) * (Ha x * Hb x)) * Wenv w := by ring
    have ht2 : |Aa * Rb| ≤
        |σ| ^ 3 * (((|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * Cb) * Wenv w) := by
      rw [abs_mul]
      have hc2 : 0 ≤ (|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * Cb :=
        mul_nonneg
          (add_nonneg (add_nonneg (abs_nonneg _) hGa0) (mul_nonneg (by norm_num) hHa0)) hCb0
      calc
        |Aa| * |Rb|
          ≤ ((|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * (1 + ‖w‖ + ‖w‖ ^ 2)) *
              (Cb * |σ| ^ 3 * ‖w‖ ^ 3) :=
            mul_le_mul hAa_le hRb (abs_nonneg _) (by positivity)
        _ = |σ| ^ 3 * (((|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * Cb) *
              ((1 + ‖w‖ + ‖w‖ ^ 2) * ‖w‖ ^ 3)) := by ring
        _ ≤ |σ| ^ 3 * (((|φa x| + Ga x + (1 / 2 : ℝ) * Ha x) * Cb) * Wenv w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_poly hc2) (pow_nonneg hσ0 3)
    have ht3 : |Ra * Ab| ≤
        |σ| ^ 3 * ((Ca * (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x)) * Wenv w) := by
      rw [abs_mul]
      have hc3 : 0 ≤ Ca * (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x) :=
        mul_nonneg hCa0
          (add_nonneg (add_nonneg (abs_nonneg _) hGb0) (mul_nonneg (by norm_num) hHb0))
      calc
        |Ra| * |Ab|
          ≤ (Ca * |σ| ^ 3 * ‖w‖ ^ 3) *
              ((|φb x| + Gb x + (1 / 2 : ℝ) * Hb x) * (1 + ‖w‖ + ‖w‖ ^ 2)) :=
            mul_le_mul hRa hAb_le (abs_nonneg _) (by positivity)
        _ = |σ| ^ 3 * ((Ca * (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x)) *
              ((1 + ‖w‖ + ‖w‖ ^ 2) * ‖w‖ ^ 3)) := by ring
        _ ≤ |σ| ^ 3 * ((Ca * (|φb x| + Gb x + (1 / 2 : ℝ) * Hb x)) * Wenv w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_poly hc3) (pow_nonneg hσ0 3)
    have ht4 : |Ra * Rb| ≤ |σ| ^ 3 * ((Ca * Cb) * Wenv w) := by
      rw [abs_mul]
      have h1 : |Ra| * |Rb| ≤ (Ca * Cb) * |σ| ^ 6 * ‖w‖ ^ 6 := by
        calc
          |Ra| * |Rb| ≤ (Ca * |σ| ^ 3 * ‖w‖ ^ 3) * (Cb * |σ| ^ 3 * ‖w‖ ^ 3) :=
            mul_le_mul hRa hRb (abs_nonneg _) (by positivity)
          _ = (Ca * Cb) * |σ| ^ 6 * ‖w‖ ^ 6 := by ring
      have hw6 : ‖w‖ ^ 6 ≤ Wenv w := by
        have hexp : ‖w‖ ^ 6 + (‖w‖ ^ 3 + ‖w‖ ^ 4 + ‖w‖ ^ 5) = Wenv w := by dsimp [Wenv]; ring
        rw [← hexp]
        exact le_add_of_nonneg_right
          (add_nonneg (add_nonneg (pow_nonneg hw0 3) (pow_nonneg hw0 4)) (pow_nonneg hw0 5))
      have hCaCb : 0 ≤ Ca * Cb := mul_nonneg hCa0 hCb0
      calc
        |Ra| * |Rb| ≤ (Ca * Cb) * |σ| ^ 6 * ‖w‖ ^ 6 := h1
        _ ≤ (Ca * Cb) * |σ| ^ 3 * Wenv w :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ6 hCaCb) hw6
              (pow_nonneg hw0 6) (mul_nonneg hCaCb (pow_nonneg hσ0 3))
        _ = |σ| ^ 3 * ((Ca * Cb) * Wenv w) := by ring
    calc
      |_ + Aa * Rb + Ra * Ab + Ra * Rb|
        ≤ |_ + Aa * Rb + Ra * Ab| + |Ra * Rb| := abs_add_le _ _
      _ ≤ |_ + Aa * Rb| + |Ra * Ab| + |Ra * Rb| := by gcongr; exact abs_add_le _ _
      _ ≤ |_| + |Aa * Rb| + |Ra * Ab| + |Ra * Rb| := by gcongr; exact abs_add_le _ _
      _ ≤ |σ| ^ 3 * (Mx x * Wenv w) := by
        dsimp [Mx]; linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (K + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun {σ} hσ0 hσd ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hσ0
  rw [Real.dist_eq, sub_zero] at hσd
  have hσ1 : |σ| ≤ 1 := (lt_min_iff.mp hσd).1.le
  have hσε : |σ| < ε / (K + 1) := (lt_min_iff.mp hσd).2
  rw [Real.dist_eq, div_sub' (pow_ne_zero 2 hσ0), abs_div, abs_pow, sq_abs]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
  calc
    _ ≤ (K * |σ| ^ 3) / σ ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ hσ2.le
        have hb := hbound σ hσ1
        dsimp only [φa, φb] at hb
        exact hb
    _ = K * |σ| := by
        rw [← sq_abs σ]
        have hne : |σ| ≠ 0 := abs_ne_zero.mpr hσ0
        field_simp
    _ < (K + 1) * (ε / (K + 1)) := by
        nlinarith [abs_nonneg σ]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Theorem 4 (`\label{th_cov}`, `IGWS_v3.tex:841-852`)**:
The leading `O(σ²)` sensitivity of the estimator covariance matrix under additive independent
isotropic noise `X̃ = X + σ W` equals the Wasserstein covariance plus the symmetrized
estimator-Laplacian covariance:
`lim_{σ → 0} (Var[θ̂(X + σ W)]_{ab} - Var[θ̂(X)]_{ab}) / σ² =`
`  E[⟪∇θ̂_a, ∇θ̂_b⟫] + (1/2) (Cov(θ̂_a, Δθ̂_b) + Cov(θ̂_b, Δθ̂_a))`. -/
theorem wassersteinCov_eq_noise_sensitivity
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hP : HasRobustnessMoments P est) (hQ : IsIsotropicNoise Q)
    (h_int_noisy : ∀ (a : Fin m) (σ : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ est (p.1 + σ • p.2) a)
      (P.prod Q))
    (h_int_prod : ∀ (a b : Fin m) (σ : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est (p.1 + σ • p.2) a * est (p.1 + σ • p.2) b) (P.prod Q))
    (a b : Fin m) :
    Tendsto (fun σ : ℝ ↦ (noisyCov P Q est σ a b - cleanCov P est a b) / σ ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x)
            (gradient (fun y ↦ est y b) x) ∂P) +
          (1 / 2 : ℝ) *
            (covOf P (fun x ↦ est x a) (fun x ↦ laplacianVec (fun y ↦ est y b) x) +
             covOf P (fun x ↦ est x b) (fun x ↦ laplacianVec (fun y ↦ est y a) x)))) := by
  let μa : ℝ := ∫ x, est x a ∂P
  let μb : ℝ := ∫ x, est x b ∂P
  let δa : ℝ := (1 / 2 : ℝ) * ∫ x, laplacianVec (fun y ↦ est y a) x ∂P
  let δb : ℝ := (1 / 2 : ℝ) * ∫ x, laplacianVec (fun y ↦ est y b) x ∂P
  let fa : ℝ → ℝ := fun σ ↦ ((∫ p, est (p.1 + σ • p.2) a ∂(P.prod Q)) - μa) / σ ^ 2
  let fb : ℝ → ℝ := fun σ ↦ ((∫ p, est (p.1 + σ • p.2) b ∂(P.prod Q)) - μb) / σ ^ 2
  let fab : ℝ → ℝ := fun σ ↦
    ((∫ p, est (p.1 + σ • p.2) a * est (p.1 + σ • p.2) b ∂(P.prod Q)) -
      ∫ x, est x a * est x b ∂P) / σ ^ 2
  have hfa : Tendsto fa (𝓝[≠] 0) (𝓝 δa) :=
    tendsto_noisy_mean_sub_div_sq hP hQ h_int_noisy a
  have hfb : Tendsto fb (𝓝[≠] 0) (𝓝 δb) :=
    tendsto_noisy_mean_sub_div_sq hP hQ h_int_noisy b
  have hfab : Tendsto fab (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ x, (est x a * laplacianVec (fun y ↦ est y b) x +
          est x b * laplacianVec (fun y ↦ est y a) x) ∂P +
        ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x)
          (gradient (fun y ↦ est y b) x) ∂P)) :=
    tendsto_noisy_prod_sub_div_sq hP hQ h_int_prod a b
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2 * (fa σ * fb σ)) (𝓝[≠] 0) (𝓝 (0 ^ 2 * (δa * δb))) :=
    Tendsto.mul (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.pow 2).tendsto 0))
      (hfa.mul hfb)
  have hprod_means :
      Tendsto (fun σ : ℝ ↦ fa σ * μb + μa * fb σ + σ ^ 2 * (fa σ * fb σ))
        (𝓝[≠] 0) (𝓝 (δa * μb + μa * δb + 0 ^ 2 * (δa * δb))) :=
    ((hfa.mul_const μb).add (hfb.const_mul μa)).add hsq
  have hsub := hfab.sub hprod_means
  have hev : (fun σ : ℝ ↦ (noisyCov P Q est σ a b - cleanCov P est a b) / σ ^ 2) =ᶠ[𝓝[≠] 0]
      fun σ : ℝ ↦ fab σ - (fa σ * μb + μa * fb σ + σ ^ 2 * (fa σ * fb σ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hσ
    simp only [noisyCov, cleanCov, covOf, Matrix.of_apply, fab, fa, fb, μa, μb]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp
    ring
  rw [tendsto_congr' hev]
  have hlap_ab := integral_finset_sum_measure P Finset.univ
    (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
      est x a * hessianEntry (fun y ↦ est y b) x i i)
    (fun i _ ↦ hP.integrable_est_mul_hess a b i i)
  have hlap_ba := integral_finset_sum_measure P Finset.univ
    (fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
      est x b * hessianEntry (fun y ↦ est y a) x i i)
    (fun i _ ↦ hP.integrable_est_mul_hess b a i i)
  have ha_eq : (fun x ↦ est x a * laplacianVec (fun y ↦ est y b) x) =
      fun x ↦ ∑ i : Fin d, est x a * hessianEntry (fun y ↦ est y b) x i i := by
    ext x; simp [laplacianVec_eq_sum_hessianEntry_diag, Finset.mul_sum]
  have hb_eq : (fun x ↦ est x b * laplacianVec (fun y ↦ est y a) x) =
      fun x ↦ ∑ i : Fin d, est x b * hessianEntry (fun y ↦ est y a) x i i := by
    ext x; simp [laplacianVec_eq_sum_hessianEntry_diag, Finset.mul_sum]
  have hint_split :
      (∫ x, (est x a * laplacianVec (fun y ↦ est y b) x +
        est x b * laplacianVec (fun y ↦ est y a) x) ∂P) =
      (∫ x, est x a * laplacianVec (fun y ↦ est y b) x ∂P) +
        (∫ x, est x b * laplacianVec (fun y ↦ est y a) x ∂P) := by
    have hfun : (fun x ↦ est x a * laplacianVec (fun y ↦ est y b) x +
        est x b * laplacianVec (fun y ↦ est y a) x) =
        fun x ↦ (∑ i : Fin d, est x a * hessianEntry (fun y ↦ est y b) x i i) +
          (∑ i : Fin d, est x b * hessianEntry (fun y ↦ est y a) x i i) := by
      ext x; rw [congrFun ha_eq x, congrFun hb_eq x]
    rw [hfun, congrArg (fun f ↦ ∫ x, f x ∂P) ha_eq, congrArg (fun f ↦ ∫ x, f x ∂P) hb_eq]
    exact integral_add hlap_ab.1 hlap_ba.1
  have hlim_eq :
      (1 / 2 : ℝ) * ∫ x, (est x a * laplacianVec (fun y ↦ est y b) x +
          est x b * laplacianVec (fun y ↦ est y a) x) ∂P +
        ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x)
          (gradient (fun y ↦ est y b) x) ∂P -
        (δa * μb + μa * δb + 0 ^ 2 * (δa * δb)) =
      (∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x)
          (gradient (fun y ↦ est y b) x) ∂P) +
        (1 / 2 : ℝ) *
          (covOf P (fun x ↦ est x a) (fun x ↦ laplacianVec (fun y ↦ est y b) x) +
           covOf P (fun x ↦ est x b) (fun x ↦ laplacianVec (fun y ↦ est y a) x)) := by
    simp only [covOf, δa, δb, μa, μb, hint_split]
    ring
  rwa [hlim_eq] at hsub

/-- **Corollary to Theorem 4 (`IGWS_v3.tex:848-851`)**:
When `Δθ̂_a` is constant for every coordinate `a` (for instance, when `θ̂` is quadratic in `x`,
as in the Wasserstein moment estimator of Corollary 1), the Laplacian covariance terms vanish
and the Wasserstein covariance equals the exact leading noise-sensitivity limit. -/
theorem wassersteinCov_eq_noise_sensitivity_of_const_laplacian
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hP : HasRobustnessMoments P est) (hQ : IsIsotropicNoise Q)
    (h_int_noisy : ∀ (a : Fin m) (σ : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ est (p.1 + σ • p.2) a)
      (P.prod Q))
    (h_int_prod : ∀ (a b : Fin m) (σ : ℝ), Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        est (p.1 + σ • p.2) a * est (p.1 + σ • p.2) b) (P.prod Q))
    (hlap_const : ∀ a : Fin m, ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      laplacianVec (fun y ↦ est y a) x = c)
    (a b : Fin m) :
    Tendsto (fun σ : ℝ ↦ (noisyCov P Q est σ a b - cleanCov P est a b) / σ ^ 2)
      (𝓝[≠] 0)
      (𝓝 (∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y a) x)
        (gradient (fun y ↦ est y b) x) ∂P)) := by
  obtain ⟨ca, hca⟩ := hlap_const a
  obtain ⟨cb, hcb⟩ := hlap_const b
  have h := wassersteinCov_eq_noise_sensitivity hP hQ h_int_noisy h_int_prod a b
  have hca_fn : (fun x ↦ laplacianVec (fun y ↦ est y a) x) = fun _ ↦ ca := funext hca
  have hcb_fn : (fun x ↦ laplacianVec (fun y ↦ est y b) x) = fun _ ↦ cb := funext hcb
  rw [hca_fn, hcb_fn, covOf_const_right, covOf_const_right] at h
  simpa using h

end Robustness

section WassersteinCramerRao

variable {d m : ℕ}

/-- Discriminant Cauchy--Schwarz inequality (`\eqref{CS}`, `IGWS_v3.tex:1194-1201`):
if `0 ≤ ∫ x, ‖t • U x + V x‖ ^ 2 ∂P` for all `t : ℝ`, then
`(∫ x, ⟪U x, V x⟫ ∂P) ^ 2 ≤ (∫ x, ‖U x‖ ^ 2 ∂P) * (∫ x, ‖V x‖ ^ 2 ∂P)`. -/
theorem integral_inner_sq_le_of_quad_nonneg
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    (U V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hU2 : Integrable (fun x ↦ ‖U x‖ ^ 2) P)
    (hUV : Integrable (fun x ↦ inner (𝕜 := ℝ) (U x) (V x)) P)
    (hV2 : Integrable (fun x ↦ ‖V x‖ ^ 2) P) :
    (∫ x, inner (𝕜 := ℝ) (U x) (V x) ∂P) ^ 2 ≤
      (∫ x, ‖U x‖ ^ 2 ∂P) * (∫ x, ‖V x‖ ^ 2 ∂P) := by
  set A : ℝ := ∫ x, ‖U x‖ ^ 2 ∂P
  set B : ℝ := ∫ x, inner (𝕜 := ℝ) (U x) (V x) ∂P
  set C : ℝ := ∫ x, ‖V x‖ ^ 2 ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    have hpt : (fun x ↦ ‖t • U x + V x‖ ^ 2) =
        fun x ↦ (t ^ 2 * ‖U x‖ ^ 2 + (2 * t) * inner (𝕜 := ℝ) (U x) (V x)) + ‖V x‖ ^ 2 := by
      ext x
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left, RCLike.conj_to_real]
      ring
    have hint1 : Integrable
        (fun x ↦ t ^ 2 * ‖U x‖ ^ 2 + (2 * t) * inner (𝕜 := ℝ) (U x) (V x)) P :=
      (hU2.const_mul (t ^ 2)).add (hUV.const_mul (2 * t))
    have hnonneg : 0 ≤ ∫ x, ‖t • U x + V x‖ ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg _
    rw [hpt, integral_add hint1 hV2,
      integral_add (hU2.const_mul (t ^ 2)) (hUV.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [A, B, C]
    linarith
  by_cases hA : A = 0
  · rw [hA, zero_mul]
    by_contra hB
    push Not at hB
    have hB_ne : B ≠ 0 := by intro h0; rw [h0] at hB; norm_num at hB
    have hneg := hquad (-(C + 1) / (2 * B))
    rw [hA] at hneg
    have hcalc : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
      field_simp
      ring
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hdisc := hquad (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hcalc, div_nonneg_iff] at hdisc
    rcases hdisc with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Appendix A: Wasserstein--Cramér--Rao quadratic form inequality (`\eqref{eq:WCR}`,
`IGWS_v3.tex:1203-1247`)**:
Given an estimator `est : ℝ^d → ℝ^m`, Wasserstein score functions `scoreW : Fin m → ℝ^d → ℝ`,
Wasserstein covariance `V_W`, Wasserstein information matrix `G_W` (`G_W.PosDef`), and Jacobian
`J_{ij} = ∂_{θ_j} E_θ[est_i] = E_θ[⟪∇ est_i, ∇ S^W_j⟫]`, every `a : Fin m → ℝ` satisfies
`aᵀ (J G_W⁻¹ Jᵀ) a ≤ aᵀ V_W a`. -/
theorem wassersteinCramerRao_quadForm
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (V_W G_W J : Matrix (Fin m) (Fin m) ℝ)
    (hV_eq : ∀ i j : Fin m,
      V_W i j = ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
        (gradient (fun y ↦ est y j) x) ∂P)
    (hG_eq : ∀ i j : Fin m,
      G_W i j = ∫ x, inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) ∂P)
    (hJ_eq : ∀ i j : Fin m,
      J i j = ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x) ∂P)
    (hG_posDef : G_W.PosDef)
    (h_int_est : ∀ i j : Fin m,
      Integrable (fun x ↦ inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
        (gradient (fun y ↦ est y j) x)) P)
    (h_int_score : ∀ i j : Fin m,
      Integrable (fun x ↦ inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) P)
    (h_int_cross : ∀ i j : Fin m,
      Integrable (fun x ↦ inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
        (gradient (scoreW j) x)) P)
    (a : Fin m → ℝ) :
    dotProduct a ((J * G_W⁻¹ * Jᵀ) *ᵥ a) ≤ dotProduct a (V_W *ᵥ a) := by
  let b : Fin m → ℝ := G_W⁻¹ *ᵥ (Jᵀ *ᵥ a)
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∑ i : Fin m, a i • gradient (fun y ↦ est y i) x
  let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∑ j : Fin m, b j • gradient (scoreW j) x
  have hU_exp :
      Integrable (fun x ↦ ‖U x‖ ^ 2) P ∧
      (∫ x, ‖U x‖ ^ 2 ∂P) = dotProduct a (V_W *ᵥ a) := by
    have hpt : (fun x ↦ ‖U x‖ ^ 2) = fun x ↦ ∑ i : Fin m, ∑ j : Fin m,
        (a i * a j) * inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
          (gradient (fun y ↦ est y j) x) := by
      ext x
      rw [← real_inner_self_eq_norm_sq]
      simp only [U, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      ring
    have hi := integral_finset_sum_measure P Finset.univ
      (fun i x ↦ ∑ j : Fin m, (a i * a j) *
        inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (fun y ↦ est y j) x))
      (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
        (fun j x ↦ (a i * a j) *
          inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (fun y ↦ est y j) x))
        (fun j _ ↦ (h_int_est i j).const_mul (a i * a j))).1)
    refine ⟨hpt ▸ hi.1, ?_⟩
    rw [hpt, ← hi.2]
    have hinner (i : Fin m) :
        (∫ x, ∑ j : Fin m, (a i * a j) *
          inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (fun y ↦ est y j) x) ∂P) =
        ∑ j : Fin m, (a i * a j) * V_W i j := by
      have hj := integral_finset_sum_measure P Finset.univ
        (fun j x ↦ (a i * a j) *
          inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (fun y ↦ est y j) x))
        (fun j _ ↦ (h_int_est i j).const_mul (a i * a j))
      rw [← hj.2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hV_eq i j]
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hV_exp :
      Integrable (fun x ↦ ‖V x‖ ^ 2) P ∧
      (∫ x, ‖V x‖ ^ 2 ∂P) = dotProduct b (G_W *ᵥ b) := by
    have hpt : (fun x ↦ ‖V x‖ ^ 2) = fun x ↦ ∑ i : Fin m, ∑ j : Fin m,
        (b i * b j) * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) := by
      ext x
      rw [← real_inner_self_eq_norm_sq]
      simp only [V, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      ring
    have hi := integral_finset_sum_measure P Finset.univ
      (fun i x ↦ ∑ j : Fin m, (b i * b j) *
        inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x))
      (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
        (fun j x ↦ (b i * b j) *
          inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x))
        (fun j _ ↦ (h_int_score i j).const_mul (b i * b j))).1)
    refine ⟨hpt ▸ hi.1, ?_⟩
    rw [hpt, ← hi.2]
    have hinner (i : Fin m) :
        (∫ x, ∑ j : Fin m, (b i * b j) *
          inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) ∂P) =
        ∑ j : Fin m, (b i * b j) * G_W i j := by
      have hj := integral_finset_sum_measure P Finset.univ
        (fun j x ↦ (b i * b j) *
          inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x))
        (fun j _ ↦ (h_int_score i j).const_mul (b i * b j))
      rw [← hj.2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hG_eq i j]
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hUV_exp :
      Integrable (fun x ↦ inner (𝕜 := ℝ) (U x) (V x)) P ∧
      (∫ x, inner (𝕜 := ℝ) (U x) (V x) ∂P) = dotProduct a (J *ᵥ b) := by
    have hpt : (fun x ↦ inner (𝕜 := ℝ) (U x) (V x)) =
        fun x ↦ ∑ i : Fin m, ∑ j : Fin m,
          (a i * b j) * inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x) := by
      ext x
      simp only [U, V, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hi := integral_finset_sum_measure P Finset.univ
      (fun i x ↦ ∑ j : Fin m, (a i * b j) *
        inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x))
      (fun i _ ↦ (integral_finset_sum_measure P Finset.univ
        (fun j x ↦ (a i * b j) *
          inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x))
        (fun j _ ↦ (h_int_cross i j).const_mul (a i * b j))).1)
    refine ⟨hpt ▸ hi.1, ?_⟩
    rw [hpt, ← hi.2]
    have hinner (i : Fin m) :
        (∫ x, ∑ j : Fin m, (a i * b j) *
          inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x) ∂P) =
        ∑ j : Fin m, (a i * b j) * J i j := by
      have hj := integral_finset_sum_measure P Finset.univ
        (fun j x ↦ (a i * b j) *
          inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x))
        (fun j _ ↦ (h_int_cross i j).const_mul (a i * b j))
      rw [← hj.2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hJ_eq i j]
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hCS := integral_inner_sq_le_of_quad_nonneg P U V hU_exp.1 hUV_exp.1 hV_exp.1
  rw [hUV_exp.2, hU_exp.2, hV_exp.2] at hCS
  have hG_inv_mul : G_W * G_W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G_W hG_posDef.det_pos.ne'.isUnit
  have hb_quad : dotProduct b (G_W *ᵥ b) = dotProduct a ((J * G_W⁻¹ * Jᵀ) *ᵥ a) := by
    have hGb : G_W *ᵥ b = Jᵀ *ᵥ a := by
      dsimp [b]
      rw [Matrix.mulVec_mulVec, hG_inv_mul, Matrix.one_mulVec]
    rw [hGb]
    dsimp [b]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  have hJb : dotProduct a (J *ᵥ b) = dotProduct a ((J * G_W⁻¹ * Jᵀ) *ᵥ a) := by
    dsimp [b]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hJb, hb_quad] at hCS
  set q : ℝ := dotProduct a ((J * G_W⁻¹ * Jᵀ) *ᵥ a)
  set v : ℝ := dotProduct a (V_W *ᵥ a)
  have hq0 : 0 ≤ q := by
    rw [← hb_quad, ← hV_exp.2]
    exact integral_nonneg fun x ↦ sq_nonneg _
  rcases hq0.eq_or_lt with hq_eq | hq_pos
  · rw [← hq_eq, ← hU_exp.2]
    exact integral_nonneg fun x ↦ sq_nonneg _
  · exact le_of_mul_le_mul_left (by nlinarith) hq_pos

/-- **Matrix Loewner-order form of the Wasserstein--Cramér--Rao inequality (`\eqref{eq:WCR}`)**:
`Var^W_θ[θ̂] - J(θ) G_W(θ)⁻¹ J(θ)ᵀ` is symmetric positive semidefinite. -/
theorem wassersteinCramerRao_posSemidef
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    (est : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (V_W G_W J : Matrix (Fin m) (Fin m) ℝ)
    (hV_symm : V_W.IsSymm)
    (hV_eq : ∀ i j : Fin m,
      V_W i j = ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
        (gradient (fun y ↦ est y j) x) ∂P)
    (hG_eq : ∀ i j : Fin m,
      G_W i j = ∫ x, inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) ∂P)
    (hJ_eq : ∀ i j : Fin m,
      J i j = ∫ x, inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x) (gradient (scoreW j) x) ∂P)
    (hG_posDef : G_W.PosDef)
    (h_int_est : ∀ i j : Fin m,
      Integrable (fun x ↦ inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
        (gradient (fun y ↦ est y j) x)) P)
    (h_int_score : ∀ i j : Fin m,
      Integrable (fun x ↦ inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) P)
    (h_int_cross : ∀ i j : Fin m,
      Integrable (fun x ↦ inner (𝕜 := ℝ) (gradient (fun y ↦ est y i) x)
        (gradient (scoreW j) x)) P) :
    (V_W - J * G_W⁻¹ * Jᵀ).PosSemidef := by
  have hGinv_symm : G_W⁻¹.IsSymm := hG_posDef.1.inv
  have hRHS_symm : (J * G_W⁻¹ * Jᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hGinv_symm.eq, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hV_symm.sub hRHS_symm, fun a ↦ ?_⟩
  have hquad := wassersteinCramerRao_quadForm P est scoreW V_W G_W J
    hV_eq hG_eq hJ_eq hG_posDef h_int_est h_int_score h_int_cross a
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact hquad

/-- **Errata witness for `\eqref{eq:WCR}` (`README.md#formalization-notes`)**:
For `d = m = 2`, Gaussian location model (`G_W = I_2`), and estimator `θ̂(x) = (x_1, 0)`,
the Jacobian `J_{ab} = ∂_{θ_b} E_θ[θ̂_a]` is `[[0, 1], [0, 0]]` with
`Var^W_θ[θ̂] = [[1, 0], [0, 0]]`, so `Var^W_θ[θ̂] - J G_W⁻¹ Jᵀ = 0 ⪰ 0`, whereas the transposed
product `Jᵀ G_W⁻¹ J` equals `[[0, 0], [0, 1]]`, violating `Var^W_θ[θ̂] ⪰ Jᵀ G_W⁻¹ J`. -/
theorem wassersteinCramerRao_printed_transpose_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let G_W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V_W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    (V_W - J * G_W⁻¹ * Jᵀ).PosSemidef ∧ ¬ (V_W - Jᵀ * G_W⁻¹ * J).PosSemidef := by
  intro J G_W V_W
  have h1 : V_W - J * G_W⁻¹ * Jᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V_W, J, G_W, Matrix.mul_apply]
  refine ⟨h1 ▸ Matrix.PosSemidef.zero, fun hbad ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hbad
  have hvec := hbad.2 ![0, 1]
  have hval : star ![0, 1] ⬝ᵥ (V_W - Jᵀ * G_W⁻¹ * J) *ᵥ ![0, 1] = -1 := by
    simp [V_W, J, G_W, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  linarith

end WassersteinCramerRao

end Papers.arxiv_2307_12508
