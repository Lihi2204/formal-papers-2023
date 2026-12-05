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
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Divergences, Scores, Metrics, and Orthogonal Decomposition in Affine Models

Formalization of Sections 2, 3, and 4 of Amari and Matsuda (2023), *Information Geometry of
Wasserstein Statistics on Shapes and Affine Deformations* (`arXiv:2307.12508`), proved under
standard Lean axioms:

## Main declarations

- `alphaDiv_pushforward_diffeo`, `klDivDensity_pushforward_diffeo`: coordinate-transformation
  invariance of Amari's `α`-divergence and the Kullback--Leibler divergence under diffeomorphisms
  of `ℝ^d` (Section 2).
- `fisherScore_eq_div`, `integral_mul_fisherScore_eq_zero`, `fisherMetric_symm`,
  `fisherMetric_posSemidef`: Fisher score log-derivative formula, zero expectation under
  differentiation under the integral sign, symmetry, and positive semidefiniteness (Section 3).
- `weightedDiv_eq_add_laplacianVec`, `isWassersteinScore_iff_continuity`,
  `wassersteinMetric_symm`, `wassersteinMetric_posSemidef`,
  `wassersteinMetric_eq_neg_weightedDiv`: equivalence between the Wasserstein score continuity
  equation `Δ_p S^W_i + ∂_i p = 0` and the Poisson equation `\eqref{eq:poisson}`, symmetry,
  positive semidefiniteness, and integration-by-parts representation `\eqref{WIM}` (Sections 2--3).
- `integral_affineDeformDensity`, `isProbabilityDensity_affineDeformDensity`,
  `firstMoment_affineDeformDensity`, `secondCenteredMoment_affineDeformDensity`: total mass,
  density property, mean `μ`, and covariance `Λ⁻¹ (Λ⁻¹)ᵀ` of the affine deformation model
  `\eqref{moment}` (Section 4).
- `wassersteinDiv_translate_add`, `wassersteinDiv_withDensity_translate_add`: orthogonal
  decomposition `D_W[f₁(x - μ₁), f₂(x - μ₂)] = D_W[f₁(x), f₂(x)] + ‖μ₁ - μ₂‖²` of shape and
  location under the `L²`-Wasserstein divergence (Proposition in Section 4).

## Source correspondence

- `IGWS_v3.tex`, Sections 2--4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2307_12508

section IntegralHelpers

private lemma integrable_finset_sum_of_mem {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end IntegralHelpers

section InvariantDivergences

variable {d : ℕ}

private lemma abs_det_fderiv_symm_mul_self
    (φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (hφ : Differentiable ℝ φ) (hφ_symm : Differentiable ℝ φ.symm)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(fderiv ℝ φ.symm (φ x)).det| * |(fderiv ℝ φ x).det| = 1 := by
  have hcomp : (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← fderiv_comp x (hφ_symm (φ x)) (hφ x)]
    have hid : (φ.symm ∘ φ) = id := funext φ.symm_apply_apply
    rw [hid, fderiv_id]
  have hdet := congr_arg ContinuousLinearMap.det hcomp
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet
  change LinearMap.det
    ((fderiv ℝ φ.symm (φ x)).toLinearMap.comp (fderiv ℝ φ x).toLinearMap) = 1 at hdet
  rw [LinearMap.det_comp] at hdet
  rw [← abs_mul]
  exact (congr_arg abs hdet).trans abs_one

/-- Coordinate-transformation invariance of Amari's `α`-divergence under a diffeomorphism `φ`
of `EuclideanSpace ℝ (Fin d)` (Section 2 of `IGWS_v3.tex`). -/
theorem alphaDiv_pushforward_diffeo (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (hφ : Differentiable ℝ φ) (hφ_symm : Differentiable ℝ φ.symm)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    alphaDiv α
      (fun y ↦ |(fderiv ℝ φ.symm y).det| * p (φ.symm y))
      (fun y ↦ |(fderiv ℝ φ.symm y).det| * q (φ.symm y)) = alphaDiv α p q := by
  rw [alphaDiv_def, alphaDiv_def]
  have hint_eq :
      (∫ y : EuclideanSpace ℝ (Fin d),
        (|(fderiv ℝ φ.symm y).det| * p (φ.symm y)) ^ ((1 + α) / 2) *
          (|(fderiv ℝ φ.symm y).det| * q (φ.symm y)) ^ ((1 - α) / 2)) =
      ∫ x : EuclideanSpace ℝ (Fin d), p x ^ ((1 + α) / 2) * q x ^ ((1 - α) / 2) := by
    have himg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      MeasurableSet.univ (fun x _ ↦ (hφ x).hasFDerivAt.hasFDerivWithinAt) φ.injective.injOn
      (fun y ↦ (|(fderiv ℝ φ.symm y).det| * p (φ.symm y)) ^ ((1 + α) / 2) *
        (|(fderiv ℝ φ.symm y).det| * q (φ.symm y)) ^ ((1 - α) / 2))
    rw [Set.image_univ.trans φ.surjective.range_eq, setIntegral_univ, setIntegral_univ] at himg
    rw [himg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hJ_mul := abs_det_fderiv_symm_mul_self φ hφ hφ_symm x
    have hJ_pos : 0 < |(fderiv ℝ φ.symm (φ x)).det| :=
      lt_of_le_of_ne (abs_nonneg _) (left_ne_zero_of_mul_eq_one hJ_mul).symm
    have hJ_nn : 0 ≤ |(fderiv ℝ φ.symm (φ x)).det| := hJ_pos.le
    simp only [φ.symm_apply_apply, smul_eq_mul]
    rw [mul_rpow hJ_nn (hp x), mul_rpow hJ_nn (hq x)]
    have hexp_one : (1 + α) / 2 + (1 - α) / 2 = 1 := by ring
    have hpow : |(fderiv ℝ φ.symm (φ x)).det| ^ ((1 + α) / 2) *
        |(fderiv ℝ φ.symm (φ x)).det| ^ ((1 - α) / 2) = |(fderiv ℝ φ.symm (φ x)).det| := by
      rw [← Real.rpow_add hJ_pos, hexp_one, Real.rpow_one]
    calc |(fderiv ℝ φ x).det| *
          ((|(fderiv ℝ φ.symm (φ x)).det| ^ ((1 + α) / 2) * p x ^ ((1 + α) / 2)) *
            (|(fderiv ℝ φ.symm (φ x)).det| ^ ((1 - α) / 2) * q x ^ ((1 - α) / 2)))
        = ((|(fderiv ℝ φ.symm (φ x)).det| ^ ((1 + α) / 2) *
            |(fderiv ℝ φ.symm (φ x)).det| ^ ((1 - α) / 2)) *
            |(fderiv ℝ φ x).det|) *
          (p x ^ ((1 + α) / 2) * q x ^ ((1 - α) / 2)) := by ring
      _ = (|(fderiv ℝ φ.symm (φ x)).det| * |(fderiv ℝ φ x).det|) *
          (p x ^ ((1 + α) / 2) * q x ^ ((1 - α) / 2)) := by rw [hpow]
      _ = p x ^ ((1 + α) / 2) * q x ^ ((1 - α) / 2) := by rw [hJ_mul, one_mul]
  rw [hint_eq]

/-- Coordinate-transformation invariance of the Kullback--Leibler divergence under a
diffeomorphism `φ` of `EuclideanSpace ℝ (Fin d)` (Section 2 of `IGWS_v3.tex`). -/
theorem klDivDensity_pushforward_diffeo
    (φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (hφ : Differentiable ℝ φ) (hφ_symm : Differentiable ℝ φ.symm)
    (p q : EuclideanSpace ℝ (Fin d) → ℝ) :
    klDivDensity
      (fun y ↦ |(fderiv ℝ φ.symm y).det| * p (φ.symm y))
      (fun y ↦ |(fderiv ℝ φ.symm y).det| * q (φ.symm y)) = klDivDensity p q := by
  rw [klDivDensity_def, klDivDensity_def]
  have himg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ ↦ (hφ x).hasFDerivAt.hasFDerivWithinAt) φ.injective.injOn
    (fun y ↦ (|(fderiv ℝ φ.symm y).det| * p (φ.symm y)) *
      Real.log ((|(fderiv ℝ φ.symm y).det| * p (φ.symm y)) /
        (|(fderiv ℝ φ.symm y).det| * q (φ.symm y))))
  rw [Set.image_univ.trans φ.surjective.range_eq, setIntegral_univ, setIntegral_univ] at himg
  rw [himg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hJ_mul := abs_det_fderiv_symm_mul_self φ hφ hφ_symm x
  have hJ_ne : |(fderiv ℝ φ.symm (φ x)).det| ≠ 0 := left_ne_zero_of_mul_eq_one hJ_mul
  simp only [φ.symm_apply_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hJ_ne]
  calc |(fderiv ℝ φ x).det| * ((|(fderiv ℝ φ.symm (φ x)).det| * p x) * Real.log (p x / q x))
      = (|(fderiv ℝ φ.symm (φ x)).det| * |(fderiv ℝ φ x).det|) *
          (p x * Real.log (p x / q x)) := by ring
    _ = p x * Real.log (p x / q x) := by rw [hJ_mul, one_mul]

end InvariantDivergences

section FisherGeometry

variable {d m : ℕ}

/-- Explicit ratio form `S^F_i(θ, x) = ∂_i p(x, θ) / p(x, θ)` of the Fisher score function when
`p(x, θ) > 0` (Section 3 of `IGWS_v3.tex`). -/
theorem fisherScore_eq_div {p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {i : Fin m} {θ : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : 0 < p θ x) (hdiff : DifferentiableAt ℝ (fun η ↦ p η x) θ) :
    fisherScore p i θ x = fderiv ℝ (fun η ↦ p η x) θ (Pi.single i 1) / p θ x := by
  rw [fisherScore_def, (hdiff.hasFDerivAt.log hp.ne').fderiv,
    smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Zero expectation of the Fisher score function `∫ p(x, θ) S^F_i(θ, x) dx = 0` under
normalization `∫ p(x, η) dx = 1` and differentiation under the integral sign
(`\eqref{eq:am36}`, Section 3 of `IGWS_v3.tex`). -/
theorem integral_mul_fisherScore_eq_zero {p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (i : Fin m) (θ : Fin m → ℝ)
    (hp_pos : ∀ x, 0 < p θ x)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun η ↦ p η x) θ)
    (hp_norm : ∀ η, ∫ x, p η x = 1)
    (h_diff_int : HasFDerivAt (fun η ↦ ∫ x, p η x) (∫ x, fderiv ℝ (fun η ↦ p η x) θ) θ)
    (h_int : Integrable (fun x ↦ fderiv ℝ (fun η ↦ p η x) θ) volume) :
    ∫ x, p θ x * fisherScore p i θ x = 0 := by
  have hconst : HasFDerivAt (fun η ↦ ∫ x, p η x) (0 : (Fin m → ℝ) →L[ℝ] ℝ) θ := by
    have hfun : (fun η ↦ ∫ x, p η x) = fun _ ↦ (1 : ℝ) := funext hp_norm
    rw [hfun]
    exact hasFDerivAt_const (1 : ℝ) θ
  have hint_zero : ∫ x, fderiv ℝ (fun η ↦ p η x) θ = 0 := h_diff_int.unique hconst
  have heval : ∫ x, fderiv ℝ (fun η ↦ p η x) θ (Pi.single i 1) = 0 := by
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).integral_comp_comm h_int
    rw [hint_zero, map_zero] at hcomm
    have hpt_eval :
        (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
          (fderiv ℝ (fun η ↦ p η x) θ)) =
        fun x ↦ fderiv ℝ (fun η ↦ p η x) θ (Pi.single i 1) := rfl
    rw [hpt_eval] at hcomm
    exact hcomm
  have hpt : (fun x ↦ p θ x * fisherScore p i θ x) =
      fun x ↦ fderiv ℝ (fun η ↦ p η x) θ (Pi.single i 1) := by
    ext x
    rw [fisherScore_eq_div (hp_pos x) (hp_diff x), mul_div_cancel₀ _ (hp_pos x).ne']
  rw [hpt, heval]

/-- Symmetry of the Fisher--Rao metric tensor `g^F_{ij}(θ) = g^F_{ji}(θ)`. -/
theorem fisherMetric_symm (p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Fin m → ℝ) :
    (fisherMetric p θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherMetric_apply]
  congr 1 with x
  ring

/-- Positive semidefiniteness of the Fisher--Rao metric tensor `g^F(θ)` when `p(x, θ) ≥ 0`
and all score products are integrable. -/
theorem fisherMetric_posSemidef {p : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : Fin m → ℝ} (hp : ∀ x, 0 ≤ p θ x)
    (hint : ∀ i j : Fin m,
      Integrable (fun x ↦ p θ x * fisherScore p i θ x * fisherScore p j θ x) volume) :
    (fisherMetric p θ).PosSemidef := by
  refine ⟨fisherMetric_symm p θ, fun v ↦ ?_⟩
  simp only [star_trivial, fisherMetric_apply, Finsupp.sum]
  have hinner : ∀ i : Fin m,
      (∑ j ∈ v.support,
        (v i * ∫ x, p θ x * fisherScore p i θ x * fisherScore p j θ x) * v j) =
      ∫ x, ∑ j ∈ v.support,
        v i * (p θ x * fisherScore p i θ x * fisherScore p j θ x) * v j := by
    intro i
    have hsum : (∑ j ∈ v.support,
        (v i * ∫ x, p θ x * fisherScore p i θ x * fisherScore p j θ x) * v j) =
        ∑ j ∈ v.support,
          ∫ x, v i * (p θ x * fisherScore p i θ x * fisherScore p j θ x) * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hsum, ← integral_finset_sum_of_integrable v.support
      (fun j _ ↦ ((hint i j).const_mul (v i)).mul_const (v j))]
  simp_rw [hinner]
  rw [← integral_finset_sum_of_integrable v.support]
  · refine integral_nonneg fun x ↦ ?_
    have hsq : (∑ i ∈ v.support, ∑ j ∈ v.support,
        v i * (p θ x * fisherScore p i θ x * fisherScore p j θ x) * v j) =
        p θ x * (∑ i ∈ v.support, v i * fisherScore p i θ x) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsq]
    exact mul_nonneg (hp x) (sq_nonneg _)
  · intro i _
    exact integrable_finset_sum_of_mem v.support
      fun j _ ↦ ((hint i j).const_mul (v i)).mul_const (v j)

end FisherGeometry

section WassersteinGeometry

variable {d m : ℕ}

private lemma differentiable_gradient_coord {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i : Fin d) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient φ y i) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  have h2 : Differentiable ℝ (fderiv ℝ φ) := h1.differentiable one_ne_zero
  have hgrad : Differentiable ℝ (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiable.comp h2
  exact (EuclideanSpace.proj i).differentiable.comp hgrad

private lemma fderiv_single_eq_gradient_coord (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ φ x (EuclideanSpace.single i 1) = gradient φ x i := by
  have h := InnerProductSpace.toDual_symm_apply
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (x := EuclideanSpace.single i 1) (y := fderiv ℝ φ x)
  rw [← h, EuclideanSpace.inner_single_right]
  simp [gradient]

/-- Expansion of the density-weighted divergence operator
`Δ_p Φ(x) = p(x) (⟪∇ log p(x), ∇ Φ(x)⟫ + Δ_x Φ(x))` for positive differentiable `p` and
`C^2` potential `Φ` (Sections 2--3 of `IGWS_v3.tex`). -/
theorem weightedDiv_eq_add_laplacianVec {p score : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : 0 < p x) (hp_diff : DifferentiableAt ℝ p x)
    (hscore : ContDiff ℝ 2 score) :
    weightedDiv p score x =
      p x * (inner (𝕜 := ℝ) (gradient (fun y ↦ Real.log (p y)) x) (gradient score x) +
        laplacianVec score x) := by
  rw [weightedDiv_def, laplacianVec_def]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ p y * gradient score y i) x (EuclideanSpace.single i 1) =
        p x * (gradient (fun y ↦ Real.log (p y)) x i * gradient score x i) +
          p x * fderiv ℝ (fun y ↦ gradient score y i) x (EuclideanSpace.single i 1) := by
    intro i
    have hgi : DifferentiableAt ℝ (fun y ↦ gradient score y i) x :=
      (differentiable_gradient_coord hscore i) x
    change fderiv ℝ (p * fun y ↦ gradient score y i) x (EuclideanSpace.single i 1) = _
    rw [fderiv_mul hp_diff hgi, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hlog_i : fderiv ℝ p x (EuclideanSpace.single i 1) =
        p x * gradient (fun y ↦ Real.log (p y)) x i := by
      rw [← fderiv_single_eq_gradient_coord _ x i, (hp_diff.hasFDerivAt.log hp.ne').fderiv,
        smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp.ne']
    rw [hlog_i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  congr 2
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Equivalence between the Wasserstein score Poisson equation (`\eqref{eq:poisson}`) and the
continuity equation `Δ_p S^W + ∂_v p = 0` at a point `x` where `p(x, θ) > 0`
(Section 3 of `IGWS_v3.tex`). -/
theorem isWassersteinScore_iff_continuity {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P → EuclideanSpace ℝ (Fin d) → ℝ} {θ v : P}
    {score : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : 0 < p θ x) (hpx_diff : DifferentiableAt ℝ (p θ) x)
    (hpθ_diff : DifferentiableAt ℝ (fun η ↦ p η x) θ) (hscore : ContDiff ℝ 2 score) :
    (inner (𝕜 := ℝ) (gradient (fun y ↦ Real.log (p θ y)) x) (gradient score x) +
      laplacianVec score x + fderiv ℝ (fun η ↦ Real.log (p η x)) θ v = 0) ↔
      weightedDiv (p θ) score x + fderiv ℝ (fun η ↦ p η x) θ v = 0 := by
  have hlog : fderiv ℝ (fun η ↦ p η x) θ v =
      p θ x * fderiv ℝ (fun η ↦ Real.log (p η x)) θ v := by
    rw [(hpθ_diff.hasFDerivAt.log hp.ne').fderiv, smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hp.ne']
  rw [weightedDiv_eq_add_laplacianVec hp hpx_diff hscore, hlog, ← mul_add,
    mul_eq_zero, or_iff_right hp.ne']

/-- Symmetry of the Wasserstein information matrix `G_W(θ)_{ij} = G_W(θ)_{ji}`. -/
theorem wassersteinMetric_symm (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    (wassersteinMetric p scoreW).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, wassersteinMetric_apply]
  congr 1 with x
  rw [real_inner_comm]

/-- Positive semidefiniteness of the Wasserstein information matrix `G_W(θ)` when `p(x) ≥ 0`
and gradient inner products are integrable. -/
theorem wassersteinMetric_posSemidef {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hint : ∀ i j : Fin m,
      Integrable (fun x ↦
        p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) volume) :
    (wassersteinMetric p scoreW).PosSemidef := by
  refine ⟨wassersteinMetric_symm p scoreW, fun v ↦ ?_⟩
  simp only [star_trivial, wassersteinMetric_apply, Finsupp.sum]
  have hinner : ∀ i : Fin m,
      (∑ j ∈ v.support,
        (v i * ∫ x, p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) * v j) =
      ∫ x, ∑ j ∈ v.support,
        v i * (p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) * v j := by
    intro i
    have hsum : (∑ j ∈ v.support,
        (v i * ∫ x, p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) * v j) =
        ∑ j ∈ v.support, ∫ x,
          v i * (p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) * v j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hsum, ← integral_finset_sum_of_integrable v.support
      (fun j _ ↦ ((hint i j).const_mul (v i)).mul_const (v j))]
  simp_rw [hinner]
  rw [← integral_finset_sum_of_integrable v.support]
  · refine integral_nonneg fun x ↦ ?_
    have hsq : (∑ i ∈ v.support, ∑ j ∈ v.support,
        v i * (p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x)) * v j) =
        p x * ‖∑ i ∈ v.support, v i • gradient (scoreW i) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsq]
    exact mul_nonneg (hp x) (sq_nonneg _)
  · intro i _
    exact integrable_finset_sum_of_mem v.support
      fun j _ ↦ ((hint i j).const_mul (v i)).mul_const (v j)

/-- Integration-by-parts representation of the Wasserstein information matrix
`G_W(θ)_{ij} = -∫ S^W_i(x, θ) Δ_p S^W_j(x, θ) dx` (`\eqref{WIM}`, Section 3 of `IGWS_v3.tex`). -/
theorem wassersteinMetric_eq_neg_weightedDiv {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {scoreW : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {i j : Fin m}
    (hibp :
      ∫ x, p x * inner (𝕜 := ℝ) (gradient (scoreW i) x) (gradient (scoreW j) x) =
        -∫ x, scoreW i x * weightedDiv p (scoreW j) x) :
    wassersteinMetric p scoreW i j = -∫ x, scoreW i x * weightedDiv p (scoreW j) x := by
  rw [wassersteinMetric_apply, hibp]

end WassersteinGeometry

section AffineDeformationMoments

variable {d : ℕ}

private def linearOpOfMatrix (Λ : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    (Λ.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma det_linearOpOfMatrix (Λ : Matrix (Fin d) (Fin d) ℝ) :
    (linearOpOfMatrix Λ).det = Λ.det := by
  rw [ContinuousLinearMap.det]
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hlin : (linearOpOfMatrix Λ).toLinearMap = Matrix.toLin b b Λ := by
    ext x i
    simp [b, Matrix.toLin_apply, linearOpOfMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlin, LinearMap.det_toLin]

private lemma hasFDerivAt_affineDeform (μ : EuclideanSpace ℝ (Fin d))
    (Λ : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (affineDeform μ Λ) (linearOpOfMatrix Λ) x := by
  have hfun : affineDeform μ Λ = fun y ↦ linearOpOfMatrix Λ y - linearOpOfMatrix Λ μ := by
    ext y i
    simp [linearOpOfMatrix, Matrix.mulVec_sub]
  rw [hfun]
  exact ((linearOpOfMatrix Λ).hasFDerivAt).sub_const _

private lemma affineDeform_image_eq_univ (μ : EuclideanSpace ℝ (Fin d))
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0) :
    affineDeform μ Λ '' univ = univ := by
  ext z
  simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨affineDeformInv μ Λ z, affineDeform_affineDeformInv μ (Ne.isUnit hΛ) z⟩

private lemma affineDeform_injOn (μ : EuclideanSpace ℝ (Fin d))
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0) :
    InjOn (affineDeform μ Λ) univ := by
  intro x _ y _ hxy
  have h := congr_arg (affineDeformInv μ Λ) hxy
  rwa [affineDeformInv_affineDeform μ (Ne.isUnit hΛ),
    affineDeformInv_affineDeform μ (Ne.isUnit hΛ)] at h

private lemma integral_abs_det_smul_comp_affineDeform {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0)
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, |Λ.det| • g (affineDeform μ Λ x) = ∫ z, g z := by
  have himg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ ↦ (hasFDerivAt_affineDeform μ Λ x).hasFDerivWithinAt)
    (affineDeform_injOn μ hΛ) g
  rw [affineDeform_image_eq_univ μ hΛ, setIntegral_univ, setIntegral_univ] at himg
  simp_rw [← det_linearOpOfMatrix Λ]
  exact himg.symm

/-- Mass preservation of the affine deformation density `p(x, (μ, Λ)) = |det Λ| f(Λ (x - μ))`
for invertible `Λ`. -/
theorem integral_affineDeformDensity (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0) :
    ∫ x, affineDeformDensity f μ Λ x = ∫ z, f z := by
  simpa [affineDeformDensity_def, smul_eq_mul] using
    integral_abs_det_smul_comp_affineDeform μ hΛ f

/-- The affine deformation density `p(x, (μ, Λ)) = |det Λ| f(Λ (x - μ))` is a Lebesgue
probability density whenever `f` is a probability density and `det Λ ≠ 0`. -/
theorem isProbabilityDensity_affineDeformDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0)
    (hf : InformationTheory.IsProbabilityDensity f) :
    InformationTheory.IsProbabilityDensity (affineDeformDensity f μ Λ) := by
  refine ⟨fun x ↦ mul_nonneg (abs_nonneg _) (hf.nonneg _), ?_,
    (integral_affineDeformDensity f μ hΛ).trans hf.integral_eq_one⟩
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ ↦ (hasFDerivAt_affineDeform μ Λ x).hasFDerivWithinAt)
    (affineDeform_injOn μ hΛ) f
  rw [affineDeform_image_eq_univ μ hΛ, integrableOn_univ, integrableOn_univ] at hiff
  have hint := hiff.mp hf.integrable
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  simp [det_linearOpOfMatrix, smul_eq_mul]

private lemma integrable_smul_self_of_hasFiniteSecondMoment
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InformationTheory.HasFiniteSecondMoment f) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f z • z) volume := by
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f z + ‖z‖ ^ 2 * f z) volume :=
    hf.isProbabilityDensity.integrable.add hf.integrable_norm_sq_mul
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ f z • z) volume :=
    hf.isProbabilityDensity.integrable.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.isProbabilityDensity.nonneg z)]
  have hle : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  calc f z * ‖z‖ ≤ f z * (1 + ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (hf.isProbabilityDensity.nonneg z)
    _ = f z + ‖z‖ ^ 2 * f z := by ring

/-- First moment (mean) of the affine deformation model: `∫ x p(x, (μ, Λ)) dx = μ`
(`\eqref{moment}`, Section 4 of `IGWS_v3.tex`). -/
theorem firstMoment_affineDeformDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0)
    (hf : IsStandardShape f) :
    ∫ x, affineDeformDensity f μ Λ x • x = μ := by
  have hunit := Ne.isUnit hΛ
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦ affineDeformDensity f μ Λ x • x) =
      fun x ↦ |Λ.det| • (f (affineDeform μ Λ x) • affineDeformInv μ Λ (affineDeform μ Λ x)) := by
    ext x
    rw [affineDeformInv_affineDeform μ hunit x, affineDeformDensity_def, mul_smul]
  rw [hrew, integral_abs_det_smul_comp_affineDeform μ hΛ
    (fun z ↦ f z • affineDeformInv μ Λ z)]
  have hsplit : (fun z : EuclideanSpace ℝ (Fin d) ↦ f z • affineDeformInv μ Λ z) =
      fun z ↦ linearOpOfMatrix Λ⁻¹ (f z • z) + f z • μ := by
    ext z i
    simp only [affineDeformInv_def, linearOpOfMatrix, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change f z * ((Λ⁻¹ *ᵥ z.ofLp) i + μ.ofLp i) = (Λ⁻¹ *ᵥ (f z • z.ofLp)) i + f z * μ.ofLp i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    refine congr_arg (· + f z * μ.ofLp i) (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  have hint_z := integrable_smul_self_of_hasFiniteSecondMoment hf.hasFiniteSecondMoment
  have hint1 :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ linearOpOfMatrix Λ⁻¹ (f z • z)) volume :=
    (linearOpOfMatrix Λ⁻¹).integrable_comp hint_z
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ f z • μ) volume :=
    hf.isProbabilityDensity.integrable.smul_const μ
  rw [hsplit, integral_add hint1 hint2, (linearOpOfMatrix Λ⁻¹).integral_comp_comm hint_z,
    integral_smul_const]
  have hm0 : ∫ z, f z • z = 0 := hf.firstMoment_eq_zero
  rw [hm0, map_zero, zero_add, hf.isProbabilityDensity.integral_eq_one, one_smul]

private lemma integrable_coord_mul_of_hasFiniteSecondMoment
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InformationTheory.HasFiniteSecondMoment f)
    (k l : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z k * z l) * f z) volume := by
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z k * z l) * f z) volume :=
    (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply l).comp (PiLp.continuous_ofLp 2 _))).aestronglyMeasurable.mul
      hf.isProbabilityDensity.integrable.aestronglyMeasurable
  refine hf.integrable_norm_sq_mul.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  have hf_nn := hf.isProbabilityDensity.nonneg z
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf_nn]
  have hk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  have hl : |z l| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z l
  have hkl : |z k| * |z l| ≤ ‖z‖ ^ 2 := by
    nlinarith [abs_nonneg (z k), abs_nonneg (z l), norm_nonneg z]
  exact mul_le_mul_of_nonneg_right hkl hf_nn

/-- Centered second moment matrix of the affine deformation model:
`∫ (x - μ)(x - μ)ᵀ p(x, (μ, Λ)) dx = Λ⁻¹ (Λ⁻¹)ᵀ` (`\eqref{moment}`, Section 4 of
`IGWS_v3.tex`). -/
theorem secondCenteredMoment_affineDeformDensity {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (μ : EuclideanSpace ℝ (Fin d)) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.det ≠ 0)
    (hf : IsStandardShape f) (i j : Fin d) :
    ∫ x, (x i - μ i) * (x j - μ j) * affineDeformDensity f μ Λ x = (Λ⁻¹ * (Λ⁻¹)ᵀ) i j := by
  have hunit := Ne.isUnit hΛ
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x i - μ i) * (x j - μ j) * affineDeformDensity f μ Λ x) =
      fun x ↦ |Λ.det| • (((affineDeformInv μ Λ (affineDeform μ Λ x)) i - μ i) *
        ((affineDeformInv μ Λ (affineDeform μ Λ x)) j - μ j) * f (affineDeform μ Λ x)) := by
    ext x
    rw [affineDeformInv_affineDeform μ hunit x, affineDeformDensity_def, smul_eq_mul]
    ring
  rw [hrew, integral_abs_det_smul_comp_affineDeform μ hΛ
    (fun z ↦ ((affineDeformInv μ Λ z) i - μ i) * ((affineDeformInv μ Λ z) j - μ j) * f z)]
  have hexp : (fun z : EuclideanSpace ℝ (Fin d) ↦
      ((affineDeformInv μ Λ z) i - μ i) * ((affineDeformInv μ Λ z) j - μ j) * f z) =
      fun z ↦ ∑ k : Fin d, ∑ l : Fin d, (Λ⁻¹ i k * Λ⁻¹ j l) * ((z k * z l) * f z) := by
    ext z
    have hi : (affineDeformInv μ Λ z) i - μ i = ∑ k : Fin d, Λ⁻¹ i k * z k := by
      simp [affineDeformInv_def, Matrix.mulVec, dotProduct]
    have hj : (affineDeformInv μ Λ z) j - μ j = ∑ l : Fin d, Λ⁻¹ j l * z l := by
      simp [affineDeformInv_def, Matrix.mulVec, dotProduct]
    rw [hi, hj, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hint_kl : ∀ k l : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Λ⁻¹ i k * Λ⁻¹ j l) * ((z k * z l) * f z)) volume := fun k l ↦
    (integrable_coord_mul_of_hasFiniteSecondMoment hf.hasFiniteSecondMoment k l).const_mul
      (Λ⁻¹ i k * Λ⁻¹ j l)
  rw [hexp, integral_finset_sum_of_integrable Finset.univ
    (fun k _ ↦ integrable_finset_sum_of_mem Finset.univ fun l _ ↦ hint_kl k l)]
  have hinner : ∀ k : Fin d,
      (∫ z, ∑ l : Fin d, (Λ⁻¹ i k * Λ⁻¹ j l) * ((z k * z l) * f z)) =
      Λ⁻¹ i k * Λ⁻¹ j k := by
    intro k
    rw [integral_finset_sum_of_integrable Finset.univ (fun l _ ↦ hint_kl k l)]
    simp_rw [integral_const_mul, hf.secondMoment_entry]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      simp [Ne.symm hlk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply]

end AffineDeformationMoments

section OrthogonalDecomposition

variable {d : ℕ}

private lemma wassersteinDiv_eq_transportCost_toReal
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    wassersteinDiv μ ν =
      (TauCeti.transportCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        μ ν).toReal := by
  have htc := TauCeti.wassersteinEDist_rpow_eq_transportCost
    (continuous_fst.edist continuous_snd).measurable
    (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (μ := μ) (ν := ν)
  simp only [ENNReal.toReal_ofNat] at htc
  rw [wassersteinDiv_def, ← Real.rpow_two, ENNReal.toReal_rpow, htc]

private lemma integrable_edist_sq_add_of_isCoupling
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.IsCoupling γ μ₁ μ₂)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖(z.1 + m₁) - (z.2 + m₂)‖ ^ 2) γ := by
  have h1 : TauCeti.HasFiniteMoment 2 γ.fst := hγ.fst_eq ▸ hμ₁
  have h2 : TauCeti.HasFiniteMoment 2 γ.snd := hγ.snd_eq ▸ hμ₂
  have hsub := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment h1 h2
  have hdom : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖m₁ - m₂‖ ^ 2) γ :=
    (hsub.const_mul 2).add (integrable_const _)
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖(z.1 + m₁) - (z.2 + m₂)‖ ^ 2) γ :=
    (((continuous_fst.add continuous_const).sub
      (continuous_snd.add continuous_const)).norm.pow 2).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have heq : (z.1 + m₁) - (z.2 + m₂) = (z.1 - z.2) + (m₁ - m₂) := by abel
  rw [heq]
  have htri : ‖(z.1 - z.2) + (m₁ - m₂)‖ ≤ ‖z.1 - z.2‖ + ‖m₁ - m₂‖ := norm_add_le _ _
  nlinarith [norm_nonneg (z.1 - z.2), norm_nonneg (m₁ - m₂),
    norm_nonneg ((z.1 - z.2) + (m₁ - m₂)),
    sq_nonneg (‖z.1 - z.2‖ - ‖m₁ - m₂‖)]

private lemma integrable_fst_of_isCoupling
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ μ₁ μ₂) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1) γ := by
  have hm1 : Integrable id μ₁ := hμ₁.memLp_id.integrable one_le_two
  rw [← hγ.fst_eq] at hm1
  exact (integrable_map_measure hm1.aestronglyMeasurable measurable_fst.aemeasurable).mp hm1

private lemma integrable_snd_of_isCoupling
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₂]
    (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ μ₁ μ₂) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2) γ := by
  have hm2 : Integrable id μ₂ := hμ₂.memLp_id.integrable one_le_two
  rw [← hγ.snd_eq] at hm2
  exact (integrable_map_measure hm2.aestronglyMeasurable measurable_snd.aemeasurable).mp hm2

private lemma integral_norm_translate_sq_eq
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    (hm₁ : ∫ x, x ∂μ₁ = 0) (hm₂ : ∫ x, x ∂μ₂ = 0)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ] (hγ : TauCeti.IsCoupling γ μ₁ μ₂)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    (∫ z, ‖(z.1 + m₁) - (z.2 + m₂)‖ ^ 2 ∂γ) =
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) + ‖m₁ - m₂‖ ^ 2 := by
  have hint_base := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
    (hγ.fst_eq ▸ hμ₁) (hγ.snd_eq ▸ hμ₂)
  have hint_sub : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 - z.2) γ :=
    (integrable_fst_of_isCoupling hμ₁ hγ).sub (integrable_snd_of_isCoupling hμ₂ hγ)
  have hint_cross : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂)) γ :=
    (((innerSL ℝ (m₁ - m₂)).integrable_comp hint_sub).const_mul 2).congr
      (ae_of_all _ fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm])
  have hexp : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖(z.1 + m₁) - (z.2 + m₂)‖ ^ 2) =
      fun z ↦ (‖z.1 - z.2‖ ^ 2 + 2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂)) +
        ‖m₁ - m₂‖ ^ 2 := by
    ext z
    have heq : (z.1 + m₁) - (z.2 + m₂) = (z.1 - z.2) + (m₁ - m₂) := by abel
    rw [heq, norm_add_sq_real]
  have hmean_sub : (∫ z, (z.1 - z.2) ∂γ) = 0 := by
    rw [integral_sub (integrable_fst_of_isCoupling hμ₁ hγ)
      (integrable_snd_of_isCoupling hμ₂ hγ)]
    have hf1 : (∫ z, z.1 ∂γ) = ∫ x, x ∂γ.fst :=
      (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
    have hf2 : (∫ z, z.2 ∂γ) = ∫ y, y ∂γ.snd :=
      (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
    rw [hf1, hf2, hγ.fst_eq, hγ.snd_eq, hm₁, hm₂, sub_self]
  have hcross_zero :
      (∫ z, 2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂) ∂γ) = 0 := by
    have hcomm :
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂)) =
        fun z ↦ 2 * (innerSL ℝ (m₁ - m₂)) (z.1 - z.2) := by
      ext z
      simp only [innerSL_apply_apply, real_inner_comm]
    rw [hcomm, integral_const_mul, (innerSL ℝ (m₁ - m₂)).integral_comp_comm hint_sub,
      hmean_sub, map_zero, mul_zero]
  have h12 :
      (∫ z, ((‖z.1 - z.2‖ ^ 2 + 2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂)) +
        ‖m₁ - m₂‖ ^ 2) ∂γ) =
      (∫ z, (‖z.1 - z.2‖ ^ 2 + 2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂)) ∂γ) +
        (∫ _, ‖m₁ - m₂‖ ^ 2 ∂γ) :=
    integral_add (hint_base.add hint_cross) (integrable_const _)
  have h1 :
      (∫ z, (‖z.1 - z.2‖ ^ 2 + 2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂)) ∂γ) =
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) + (∫ z, 2 * inner (𝕜 := ℝ) (z.1 - z.2) (m₁ - m₂) ∂γ) :=
    integral_add hint_base hint_cross
  rw [hexp, h12, h1, hcross_zero, add_zero, integral_const, probReal_univ, one_smul]

private lemma lintegral_edist_translate_sq_eq
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    (hm₁ : ∫ x, x ∂μ₁ = 0) (hm₂ : ∫ x, x ∂μ₂ = 0)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ μ₁ μ₂) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ z, edist (z.1 + m₁) (z.2 + m₂) ^ (2 : ℝ) ∂γ) =
      (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) + ENNReal.ofReal (‖m₁ - m₂‖ ^ 2) := by
  have hprob : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ.fst_eq, measure_univ]⟩
  have hint_shift := integrable_edist_sq_add_of_isCoupling hμ₁ hμ₂ hγ m₁ m₂
  have hint_base := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
    (hγ.fst_eq ▸ hμ₁) (hγ.snd_eq ▸ hμ₂)
  have hlhs :
      (∫⁻ z, edist (z.1 + m₁) (z.2 + m₂) ^ 2 ∂γ) =
      ENNReal.ofReal (∫ z, ‖(z.1 + m₁) - (z.2 + m₂)‖ ^ 2 ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_shift (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1 with z
    rw [edist_dist, dist_eq_norm, sq, ← ENNReal.ofReal_mul (norm_nonneg _), sq]
  simp_rw [ENNReal.rpow_two]
  rw [hlhs, TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_base,
    integral_norm_translate_sq_eq hμ₁ hμ₂ hm₁ hm₂ hγ m₁ m₂,
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)]

/-- Orthogonal decomposition of shape and location under the `L²`-Wasserstein divergence:
`D_W[μ₁ * δ_{m₁}, μ₂ * δ_{m₂}] = D_W[μ₁, μ₂] + ‖m₁ - m₂‖²` for centered finite-second-moment
probability measures `μ₁, μ₂` (Proposition in Section 4 of `IGWS_v3.tex`). -/
theorem wassersteinDiv_translate_add
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ₂ : TauCeti.HasFiniteMoment 2 μ₂)
    (hm₁ : ∫ x, x ∂μ₁ = 0) (hm₂ : ∫ x, x ∂μ₂ = 0)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    wassersteinDiv (μ₁.map (· + m₁)) (μ₂.map (· + m₂)) =
      wassersteinDiv μ₁ μ₂ + ‖m₁ - m₂‖ ^ 2 := by
  rw [wassersteinDiv_eq_transportCost_toReal, wassersteinDiv_eq_transportCost_toReal]
  have hmap :
      TauCeti.transportCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (μ₁.map (· + m₁)) (μ₂.map (· + m₂)) =
      TauCeti.transportCost
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          edist (z.1 + m₁) (z.2 + m₂) ^ (2 : ℝ))
        μ₁ μ₂ :=
    (TauCeti.transportCost_comp_prodMap (MeasurableEquiv.addRight m₁)
      (MeasurableEquiv.addRight m₂) μ₁ μ₂).symm
  rw [hmap, TauCeti.transportCost_def, TauCeti.transportCost_def]
  have hshift :
      (⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : TauCeti.IsCoupling γ μ₁ μ₂),
        ∫⁻ z, edist (z.1 + m₁) (z.2 + m₂) ^ (2 : ℝ) ∂γ) =
      (⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : TauCeti.IsCoupling γ μ₁ μ₂),
        ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) + ENNReal.ofReal (‖m₁ - m₂‖ ^ 2) := by
    have h_iInf_add :
        (⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (_ : TauCeti.IsCoupling γ μ₁ μ₂),
          ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) + ENNReal.ofReal (‖m₁ - m₂‖ ^ 2) =
        ⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (_ : TauCeti.IsCoupling γ μ₁ μ₂),
          ((∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) + ENNReal.ofReal (‖m₁ - m₂‖ ^ 2)) := by
      rw [ENNReal.iInf_add]
      exact iInf_congr fun _ ↦ ENNReal.iInf_add
    rw [h_iInf_add]
    exact iInf_congr fun γ ↦ iInf_congr fun hγ ↦
      lintegral_edist_translate_sq_eq hμ₁ hμ₂ hm₁ hm₂ hγ m₁ m₂
  have hne_top :
      (⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : TauCeti.IsCoupling γ μ₁ μ₂),
        ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ) ≠ ⊤ := by
    have htc := TauCeti.wassersteinEDist_rpow_eq_transportCost
      (continuous_fst.edist continuous_snd).measurable
      (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (μ := μ₁) (ν := μ₂)
    simp only [ENNReal.toReal_ofNat] at htc
    rw [← TauCeti.transportCost_def, ← htc]
    have hfin := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      (continuous_fst.edist continuous_snd).measurable hμ₁).mp hμ₂
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  rw [hshift, ENNReal.toReal_add hne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma hasFiniteMoment_two_withDensity
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InformationTheory.HasFiniteSecondMoment f) :
    TauCeti.HasFiniteMoment 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have hprob := hf.isProbabilityDensity.isProbabilityMeasure_withDensity
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (0 : EuclideanSpace ℝ (Fin d))]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_withDensity_eq_lintegral_mul₀
    hf.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal (by fun_prop)]
  have hpt : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f x)) *
      fun y : EuclideanSpace ℝ (Fin d) ↦ edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ)) =
      fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * f x) := by
    ext x
    simp only [Pi.mul_apply, edist_zero_left]
    rw [ENNReal.rpow_two, sq, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ← ENNReal.ofReal_mul (hf.isProbabilityDensity.nonneg x),
      ← ENNReal.ofReal_mul (mul_nonneg (hf.isProbabilityDensity.nonneg x) (norm_nonneg x))]
    congr 1
    ring
  rw [hpt,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable_norm_sq_mul
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hf.isProbabilityDensity.nonneg x))]
  exact ENNReal.ofReal_ne_top

private lemma integral_id_withDensity_eq_densityFirstMoment
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InformationTheory.HasFiniteSecondMoment f) :
    ∫ x, x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      InformationTheory.densityFirstMoment f := by
  rw [InformationTheory.densityFirstMoment_def,
    integral_withDensity_eq_integral_toReal_smul₀
      hf.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with x
  rw [ENNReal.toReal_ofReal (hf.isProbabilityDensity.nonneg x)]

private lemma map_add_withDensity_eq
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map (· + m) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f (x - m)) := by
  ext s hs
  rw [Measure.map_apply (measurable_id'.add_const m) hs,
    withDensity_apply _ (measurable_id'.add_const m hs),
    withDensity_apply _ hs,
    ← lintegral_indicator (measurable_id'.add_const m hs),
    ← lintegral_indicator hs]
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m) volume volume :=
    measurePreserving_sub_right volume m
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.subRight m).measurableEmbedding]
  congr 1 with y
  by_cases hy : y ∈ s
  · have hy' : y - m ∈ (fun x : EuclideanSpace ℝ (Fin d) ↦ x + m) ⁻¹' s := by
      simpa [sub_add_cancel] using hy
    simp [hy, hy']
  · have hy' : y - m ∉ (fun x : EuclideanSpace ℝ (Fin d) ↦ x + m) ⁻¹' s := by
      simpa [sub_add_cancel] using hy
    simp [hy, hy']

/-- Density form of the orthogonal decomposition of shape and locations under the
`L²`-Wasserstein divergence:
`D_W[f₁(x - μ₁), f₂(x - μ₂)] = D_W[f₁(x), f₂(x)] + ‖μ₁ - μ₂‖²`
(Proposition in Section 4 of `IGWS_v3.tex`). -/
theorem wassersteinDiv_withDensity_translate_add
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : InformationTheory.HasFiniteSecondMoment f₁)
    (hf₂ : InformationTheory.HasFiniteSecondMoment f₂)
    (hm₁ : InformationTheory.densityFirstMoment f₁ = 0)
    (hm₂ : InformationTheory.densityFirstMoment f₂ = 0)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    wassersteinDiv
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ (x - m₁)))
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ (x - m₂))) =
      wassersteinDiv
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) + ‖m₁ - m₂‖ ^ 2 := by
  have _ := hf₁.isProbabilityDensity.isProbabilityMeasure_withDensity
  have _ := hf₂.isProbabilityDensity.isProbabilityMeasure_withDensity
  rw [← map_add_withDensity_eq f₁ m₁, ← map_add_withDensity_eq f₂ m₂]
  exact wassersteinDiv_translate_add
    (hasFiniteMoment_two_withDensity hf₁)
    (hasFiniteMoment_two_withDensity hf₂)
    ((integral_id_withDensity_eq_densityFirstMoment hf₁).trans hm₁)
    ((integral_id_withDensity_eq_densityFirstMoment hf₂).trans hm₂)
    m₁ m₂

end OrthogonalDecomposition

end Papers.arxiv_2307_12508
